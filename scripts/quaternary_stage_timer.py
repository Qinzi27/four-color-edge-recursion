"""Record nonoverlapping workflow stages without profiling solver internals.

Only relative integer nanoseconds and portable stage labels enter the ledger.
Time outside ``measure`` belongs to ``unassigned_ns``; it includes bookkeeping,
not just idle time.  Saved intervals can be checked without running a producer
or consulting a clock.  A valid ledger certifies arithmetic, not clock accuracy.
"""

from copy import deepcopy
import re
from time import perf_counter_ns


_STAGE = re.compile(r"[a-z][a-z0-9_]*\Z")
_RECORD_KEYS = {"stage", "start_ns", "end_ns", "ok"}
_SNAPSHOT_KEYS = {"wall_ns", "records", "stages", "measured_ns", "unassigned_ns"}


def _nonnegative_integer(value, label):
    """Reject bool as well as fractional, negative, and nonnumeric counters."""
    if type(value) is not int or value < 0:
        raise ValueError(f"{label} must be a nonnegative integer")
    return value


def _stage_name(stage):
    """Keep stage labels portable; paths and free-form exception text are absent."""
    if type(stage) is not str or _STAGE.fullmatch(stage) is None:
        raise ValueError("stage must match [a-z][a-z0-9_]*")
    return stage


def _strict_equal(left, right):
    """Check exact JSON-compatible value types, including bool versus integer."""
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        return (left.keys() == right.keys()
                and all(_strict_equal(left[key], right[key]) for key in left))
    if isinstance(left, list):
        return (len(left) == len(right)
                and all(_strict_equal(a, b) for a, b in zip(left, right)))
    return left == right


def rebuild(wall_ns, records):
    """Validate intervals and rebuild all saved sums with no clock or solver.

    Records must already be in chronological order and may touch but must not
    overlap. Zero-duration stages are valid clock observations. This function
    cannot detect removal of an entire record: the corresponding duration will
    become unassigned unless an external experiment checks expected stage counts.
    The return value owns its containers independently of ``records``.
    """
    _nonnegative_integer(wall_ns, "wall_ns")
    if type(records) is not list:
        raise ValueError("records must be a list")
    stages, measured_ns, previous_end = {}, 0, 0
    for record in records:
        if type(record) is not dict or record.keys() != _RECORD_KEYS:
            raise ValueError("stage record fields differ")
        stage = _stage_name(record["stage"])
        start = _nonnegative_integer(record["start_ns"], "start_ns")
        end = _nonnegative_integer(record["end_ns"], "end_ns")
        if type(record["ok"]) is not bool:
            raise ValueError("ok must be boolean")
        if start < previous_end or end < start or end > wall_ns:
            raise ValueError("stage intervals overlap, reverse, or exceed wall time")
        elapsed = end - start
        totals = stages.setdefault(stage, {"elapsed_ns": 0, "count": 0, "failed": 0})
        totals["elapsed_ns"] += elapsed
        totals["count"] += 1
        totals["failed"] += int(not record["ok"])
        measured_ns += elapsed
        previous_end = end
    return {"wall_ns": wall_ns, "records": deepcopy(records), "stages": stages,
            "measured_ns": measured_ns, "unassigned_ns": wall_ns - measured_ns}


def verify(snapshot):
    """Reject altered or missing aggregate fields and return an isolated rebuild.

    This independently recomputes the arithmetic from recorded intervals. It
    deliberately does not claim historical time authenticity or stage coverage.
    Expected stage names/counts belong to the calling experiment's protocol.
    """
    if type(snapshot) is not dict or snapshot.keys() != _SNAPSHOT_KEYS:
        raise ValueError("snapshot fields differ")
    rebuilt = rebuild(snapshot["wall_ns"], snapshot["records"])
    if not _strict_equal(snapshot, rebuilt):
        raise ValueError("saved stage totals or wall accounting differ")
    return rebuilt


class TimerLedger:
    """Measure one callable at a time, retaining successful and failed intervals.

    ``snapshot`` copies current evidence and allows further work. ``finish``
    seals the wall boundary, refuses later measurements, and is idempotent.
    Both refuse calls from inside a measured callable, avoiding partial records.
    Exceptions retain their original type and value; their text is never saved.
    The injected monotonic clock is for deterministic synthetic tests.
    """

    def __init__(self, *, clock=perf_counter_ns):
        """Start the wall clock without storing its absolute origin in evidence."""
        if not callable(clock):
            raise ValueError("clock must be callable")
        self._clock = clock
        self._origin = _nonnegative_integer(clock(), "clock")
        self._last = self._origin
        self._records = []
        self._active = False
        self._finished = None

    def _elapsed(self):
        """Read and validate the monotonic counter before forming relative time."""
        current = _nonnegative_integer(self._clock(), "clock")
        if current < self._last:
            raise ValueError("clock moved backwards")
        self._last = current
        return current - self._origin

    def measure(self, stage, function, *args, **kwargs):
        """Return the callable's unchanged result and record only its interval."""
        if self._finished is not None:
            raise ValueError("ledger is finished")
        if self._active:
            raise ValueError("nested stage measurement is not allowed")
        _stage_name(stage)
        start = self._elapsed()
        self._active = True
        ok = False
        try:
            result = function(*args, **kwargs)
            ok = True
            return result
        finally:
            # Record failed callables too, including KeyboardInterrupt/SystemExit.
            # Clear active state even if the supplied clock itself is invalid.
            try:
                end = self._elapsed()
                self._records.append({"stage": stage, "start_ns": start,
                                      "end_ns": end, "ok": ok})
            finally:
                self._active = False

    def snapshot(self):
        """Return an isolated validated view without sealing an unfinished ledger."""
        if self._active:
            raise ValueError("cannot snapshot an active stage")
        if self._finished is not None:
            return deepcopy(self._finished)
        return rebuild(self._elapsed(), self._records)

    def finish(self):
        """Seal the wall boundary once; later reads return independent copies."""
        if self._active:
            raise ValueError("cannot finish an active stage")
        if self._finished is None:
            self._finished = self.snapshot()
        return deepcopy(self._finished)
