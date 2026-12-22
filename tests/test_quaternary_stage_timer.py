"""Synthetic nanosecond accounting tests; no corpus or producer is executed."""

from copy import deepcopy
import unittest

from scripts.quaternary_stage_timer import TimerLedger, rebuild, verify


def fake_clock(*readings):
    """Supply exactly the clock observations requested by a synthetic ledger."""
    return iter(readings).__next__


def record(stage="read", start=2, end=5, ok=True):
    """Construct one portable interval for mutation-based validator checks."""
    return {"stage": stage, "start_ns": start, "end_ns": end, "ok": ok}


class StageTimerTests(unittest.TestCase):
    """Check arithmetic, lifecycle, exception handling, and evidence isolation."""

    def test_callable_result_arguments_and_unassigned_accounting(self):
        ledger = TimerLedger(clock=fake_clock(100, 103, 110, 115, 119, 123))
        result = []
        self.assertIs(ledger.measure("read", lambda a, *, b: a if b else None,
                                     result, b=True), result)
        ledger.measure("read", lambda: None)
        saved = ledger.finish()
        self.assertEqual(saved, {"wall_ns": 23,
            "records": [record(start=3, end=10), record(start=15, end=19)],
            "stages": {"read": {"elapsed_ns": 11, "count": 2, "failed": 0}},
            "measured_ns": 11, "unassigned_ns": 12})
        self.assertEqual(verify(saved), saved)

    def test_exception_identity_recorded_and_ledger_can_continue(self):
        ledger = TimerLedger(clock=fake_clock(50, 52, 58, 59, 61, 65))
        error = RuntimeError("private detail is not serialized")
        def fail():
            """Raise the original exception object as a callable failure."""
            raise error
        with self.assertRaises(RuntimeError) as caught:
            ledger.measure("read", fail)
        self.assertIs(caught.exception, error)
        ledger.measure("write", lambda: None)
        saved = ledger.finish()
        self.assertFalse(saved["records"][0]["ok"])
        self.assertEqual(saved["stages"]["read"]["failed"], 1)
        self.assertEqual(saved["measured_ns"], 8)
        self.assertNotIn("private", repr(saved))

    def test_base_exception_is_recorded(self):
        ledger = TimerLedger(clock=fake_clock(0, 1, 4, 5))
        def interrupt():
            """Exercise interruption recording without interrupting the test suite."""
            raise KeyboardInterrupt()
        with self.assertRaises(KeyboardInterrupt):
            ledger.measure("run", interrupt)
        self.assertEqual(ledger.finish()["stages"]["run"]["failed"], 1)

    def test_nested_measure_is_rejected_without_nested_record(self):
        ledger = TimerLedger(clock=fake_clock(0, 1, 4, 5))
        with self.assertRaisesRegex(ValueError, "nested"):
            ledger.measure("outer", lambda: ledger.measure("inner", lambda: None))
        saved = ledger.finish()
        self.assertEqual(saved["records"], [record("outer", 1, 4, False)])

    def test_active_snapshot_and_finish_are_rejected(self):
        for method in ("snapshot", "finish"):
            with self.subTest(method=method):
                ledger = TimerLedger(clock=fake_clock(0, 1, 3, 4))
                with self.assertRaisesRegex(ValueError, "active"):
                    ledger.measure("run", getattr(ledger, method))
                self.assertEqual(ledger.finish()["stages"]["run"]["failed"], 1)

    def test_snapshot_continues_and_finish_is_idempotent_and_isolated(self):
        ledger = TimerLedger(clock=fake_clock(10, 11, 14, 15, 16, 18, 20))
        ledger.measure("read", lambda: None)
        first = ledger.snapshot()
        first["records"][0]["end_ns"] = 999
        first["stages"]["read"]["count"] = 999
        ledger.measure("write", lambda: None)
        finished = ledger.finish()
        expected = deepcopy(finished)
        finished["records"].clear()
        finished["stages"].clear()
        self.assertEqual(ledger.finish(), expected)
        self.assertEqual(ledger.snapshot(), expected)
        with self.assertRaisesRegex(ValueError, "finished"):
            ledger.measure("later", lambda: None)

    def test_empty_touching_and_zero_length_records(self):
        self.assertEqual(rebuild(7, [])["unassigned_ns"], 7)
        saved = rebuild(5, [record(start=0, end=2), record(start=2, end=2),
                            record("write", 2, 5, False)])
        self.assertEqual(saved["unassigned_ns"], 0)
        self.assertEqual(saved["stages"]["read"]["count"], 2)
        self.assertEqual(verify(saved), saved)

    def test_rebuild_and_verify_do_not_alias_input(self):
        rows = [record()]
        saved = rebuild(9, rows)
        checked = verify(saved)
        rows[0]["end_ns"] = 8
        saved["records"][0]["stage"] = "changed"
        saved["stages"]["read"]["count"] = 4
        self.assertEqual(checked, rebuild(9, [record()]))

    def test_invalid_integer_counters_and_ok(self):
        for invalid in (-1, True, False, 1.0, "1", None):
            with self.subTest(invalid=invalid):
                with self.assertRaises(ValueError):
                    rebuild(invalid, [])
                for field in ("start_ns", "end_ns"):
                    bad = record()
                    bad[field] = invalid
                    with self.assertRaises(ValueError):
                        rebuild(9, [bad])
        for invalid in (0, 1, None, "true"):
            bad = record(ok=invalid)
            with self.assertRaises(ValueError):
                rebuild(9, [bad])

    def test_invalid_stages_and_missing_record_fields(self):
        for stage in (None, "", "Read", "read file", "../read", "C:/private", "read\n"):
            with self.subTest(stage=stage):
                with self.assertRaises(ValueError):
                    rebuild(9, [record(stage=stage)])
                ledger = TimerLedger(clock=fake_clock(0))
                with self.assertRaises(ValueError):
                    ledger.measure(stage, lambda: None)
        for key in record():
            bad = record()
            del bad[key]
            with self.assertRaises(ValueError):
                rebuild(9, [bad])
        bad = record()
        bad["extra"] = "unrecognized"
        with self.assertRaises(ValueError):
            rebuild(9, [bad])

    def test_overlap_reversed_order_and_outside_wall(self):
        for rows in ([record(start=4, end=3)], [record(start=3, end=10)],
                     [record(start=1, end=5), record(start=4, end=7)],
                     [record(start=4, end=5), record(start=2, end=3)]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                rebuild(9, rows)

    def test_aggregate_tampering_missing_stage_and_boolean_numbers(self):
        original = rebuild(9, [record()])
        bad_reports = []
        for field in ("wall_ns", "measured_ns", "unassigned_ns"):
            bad = deepcopy(original)
            bad[field] += 1
            bad_reports.append(bad)
        for field in ("elapsed_ns", "count", "failed"):
            for value in (999, False):
                bad = deepcopy(original)
                bad["stages"]["read"][field] = value
                bad_reports.append(bad)
        bad = deepcopy(original)
        bad["stages"] = {}
        bad_reports.append(bad)
        for key in original:
            bad = deepcopy(original)
            del bad[key]
            bad_reports.append(bad)
        bad = deepcopy(original)
        bad["extra"] = None
        bad_reports.append(bad)
        for bad in bad_reports:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                verify(bad)

    def test_clock_rejects_invalid_values_and_backwards_observations(self):
        for value in (True, -1, 1.5, None):
            with self.subTest(value=value), self.assertRaises(ValueError):
                TimerLedger(clock=fake_clock(value))
        ledger = TimerLedger(clock=fake_clock(10, 9))
        with self.assertRaisesRegex(ValueError, "backwards"):
            ledger.measure("run", lambda: None)
        ledger = TimerLedger(clock=fake_clock(10, 11, 10))
        with self.assertRaisesRegex(ValueError, "backwards"):
            ledger.measure("run", lambda: None)
        ledger = TimerLedger(clock=fake_clock(10, 11, True))
        with self.assertRaises(ValueError):
            ledger.measure("run", lambda: None)

    def test_wrong_container_types_are_rejected(self):
        for rows in ((), {}, None, [None], [[]]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                rebuild(9, rows)
        for snapshot in ([], None, ()):
            with self.subTest(snapshot=snapshot), self.assertRaises(ValueError):
                verify(snapshot)
        with self.assertRaises(ValueError):
            TimerLedger(clock=0)


if __name__ == "__main__":
    unittest.main()
