#!/usr/bin/env python3
"""Rebuild every module, then read Lean's transitive axiom reports.

Requires Python 3.10+ and the pinned Lean compiler. A separate --audit-only
mode performs a source screen and *never* marks the kernel check successful.
No .olean files from the working tree are reused. All outputs are exclusive.
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
VERSION = "4.22.0"
DEPENDENCIES = {
    "Strip.Grid": ["Std"],
    "Strip.Cycles": ["Std"],
    "Strip.Boxes": ["Std"],
    "Strip.Concrete": ["Std"],
    "Strip.Pump": ["Strip.Grid", "Strip.Cycles", "Strip.Boxes"],
    "Strip.Affine": ["Strip.Cycles"],
    "Strip.Main": ["Strip.Pump", "Strip.Affine", "Strip.Concrete"],
    "Strip.Converse": ["Strip.Main"],
    "Strip.Return": ["Strip.Grid"],
    "Strip.Seam": ["Strip.Return"],
    "Strip.Wide": ["Strip.Seam", "Strip.Pump"],
    "Strip.Widths": ["Strip.Wide", "Strip.Main"],
    "Strip.Profiles": ["Strip.Widths"],
    "Strip.Upper": ["Strip.Grid"],
    "Strip.Resolution": ["Std"],
    "Strip.Bridge": ["Strip.Profiles", "Strip.Upper"],
    "Strip.Drift": ["Strip.Converse"],
    "Strip.Jump": ["Strip.Drift"],
    "Strip.ThreeRows": ["Strip.Grid"],
    "Strip.Examples": ["Strip.ThreeRows"],
    "Strip.Fixed": ["Strip.ThreeRows"],
    "Strip.Blocks": ["Strip.ThreeRows"],
    "Strip.Cuts": ["Strip.Blocks", "Strip.Return"],
    "Strip.Splice": ["Strip.Fixed", "Strip.Seam"],
    "Strip.Prune": ["Strip.Grid"],
    "Strip.Cells": ["Strip.Prune"],
    "Strip.Colouring": ["Strip.Prune"],
    "Strip.Degree": ["Strip.Prune"],
    "Strip.Grow": ["Strip.Degree"],
    "Strip.Cost": ["Strip.Cells", "Strip.Colouring", "Strip.Grow"],
    "Strip.Sharp": ["Strip.Cost", "Strip.Examples", "Strip.Widths", "Strip.Converse"],
    "Strip.Focus": ["Strip.Sharp"],
    "Strip.Core": ["Strip.Cost"],
    "Strip.TwoPalette": ["Strip.Cost"],
    "Strip.Tight": ["Strip.Core"],
    "Strip.Ledger": ["Strip.Focus"],
    "Strip.Connected": ["Strip.Core"],
    "Strip.Slide": ["Strip.Tight"],
    "Strip.Acyclic": ["Strip.Slide"],
    "Strip.Branches": ["Strip.Acyclic", "Strip.Connected"],
    "Strip.Label": ["Strip.TwoPalette", "Strip.Branches"],
    "Strip.Matching": ["Strip.Label"],
    "Strip.TreeCount": ["Strip.Branches"],
    "Strip.Corners": ["Strip.Tight"],
    "Strip.Incidence": ["Strip.TreeCount", "Strip.Corners"],
    "Strip.Combining": ["Strip.Ledger", "Strip.Widths"],
    "Strip.Uniqueness": ["Strip.Label"],
    "Strip.Structural": ["Strip.Incidence", "Strip.Matching", "Strip.Combining"],
    "Strip.Rays": ["Strip.Structural"],
    "Strip.LoanBlock": ["Strip.Ledger"],
    "Strip.Chart": ["Strip.Label"],
    "Strip.Angles": ["Strip.Incidence"],
    "Strip.CombAccounts": ["Strip.LoanBlock", "Strip.Blocks"],
    "Strip.Spine": ["Strip.Chart"],
    "Strip.Band": ["Strip.Chart"],
    "Strip.Shift": ["Strip.Band"],
    "Strip.Allocation": ["Strip.Band", "Strip.Angles"],
    "Strip.Rigidity": ["Strip.Shift", "Strip.Spine"],
    "Strip.Ends": ["Strip.Allocation"],
    "Strip.SideCount": ["Strip.Allocation"],
    "Strip.Total": ["Strip.Allocation"],
    "Strip.ReachSide": ["Strip.Rigidity"],
    "Strip.Outward": ["Strip.Shift"],
    "Strip.Single": ["Strip.ReachSide", "Strip.Outward", "Strip.SideCount"],
    "Strip.DryPay": ["Strip.Rigidity", "Strip.Single"],
    "Strip.Segments": ["Strip.Allocation"],
    "Strip.Settlement": ["Strip.DryPay", "Strip.Ends", "Strip.Total", "Strip.Segments", "Strip.Structural"],
    "Strip.Stairs": ["Strip.Cuts", "Strip.Splice", "Strip.Widths"],
    "Strip.Combs": ["Strip.Cuts", "Strip.Splice", "Strip.Widths"],
    "Strip.Short": ["Strip.Fixed"],
    "Strip.Medium": ["Strip.Fixed"],
    "Strip.Tall": ["Strip.Fixed"],
    "Strip.Large": ["Strip.Fixed"],
    "Strip.Verified": ["Strip.Examples", "Strip.Short", "Strip.Medium", "Strip.Tall", "Strip.Large", "Strip.Bridge"],
    "Strip.Lower": ["Strip.Stairs", "Strip.Combs", "Strip.Verified", "Strip.Sharp", "Strip.Focus"],
    "Strip.Results": ["Strip.Rays", "Strip.Lower"],
    "Strip.Eighteen": ["Strip.Results", "Strip.Settlement"],
    "Strip.Offsets": ["Strip.Eighteen"],
    "Strip.Endpoint": ["Strip.Offsets"],
    "Strip.Transfers": ["Strip.Total"],
    "Strip.PairEnd": ["Strip.Transfers"],
    "Strip.Fees": ["Strip.Transfers"],
    "Strip.Donors": ["Strip.Transfers"],
    "Strip.Tile": ["Strip.Rigidity", "Strip.Allocation"],
    "Strip.WindowDefs": ["Strip.Tile"],
    "Strip.Window": ["Strip.WindowDefs", "Strip.Donors"],
    "Strip.LowCost": ["Strip.WindowDefs", "Strip.Fees"],
    "Strip.PropTrace": ["Lean"],
    "Strip.Sieve": ["Strip.PropTrace", "Strip.LowCost"],
    "Strip.Interior": ["Strip.Window", "Strip.LowCost", "Strip.Settlement", "Strip.Sieve"],
    "Strip.Fifteen": ["Strip.PairEnd", "Strip.Settlement", "Strip.Results", "Strip.Interior"],
    "Strip.TailCut": ["Strip.Endpoint", "Strip.Bridge"],
    "Strip.SideFence": ["Strip.TwoPalette"],
    "Strip.DenseIndex": ["Strip.Grid"],
    "Strip.StateSize": ["Strip.Grid"],
    "Strip.CodeBook": ["Strip.Grid"],
    "Strip.Exchange": ["Strip.Wide"],
    "Strip.SmallKey": ["Strip.StateSize", "Strip.CodeBook", "Strip.Exchange"],
    "Strip.DenseCut": ["Strip.Exchange", "Strip.CodeBook", "Strip.StateSize", "Strip.DenseIndex"],
    "Strip.Peak": ["Strip.SmallKey", "Strip.DenseCut", "Strip.TailCut"],
    "Strip.LocalPath": ["Strip.Exchange"],
    "Strip.PathCap": ["Strip.LocalPath", "Strip.TailCut"],
    "Strip.PathComplete": ["Strip.PathCap"],
    "Strip.FiniteTail": ["Strip.Peak", "Strip.PathComplete"],
    "Strip.Anchors": ["Strip.Peak"],
    "Strip.ShortReturn": ["Strip.Anchors"],
    "Strip.Neutral": ["Strip.ShortReturn"],
    "Strip.Residues": ["Strip.Neutral", "Strip.Endpoint"],
    "Strip.GapTest": ["Strip.Residues"],
    "Strip.BoardCheck": ["Strip.Grid"],
    "Strip.CornerCost": ["Strip.PropTrace"],
    "Strip.FeeWords": ["Strip.CornerCost"],
    "Strip.RowLedger": ["Strip.Angles"],
    "Strip.UnitRow": ["Std"],
    "Strip.WordBound": ["Std"],
    "Strip.CornerGrid": ["Strip.CornerCost", "Strip.RowLedger", "Strip.Chart"],
    "Strip.CornerSharp": ["Strip.CornerGrid"],
    "Strip.CornerSum": ["Strip.CornerGrid"],
    "Strip.RowWindow": ["Strip.RowLedger", "Strip.UnitRow"],
    "Strip.StandardRun": ["Strip.RowWindow"],
    "Strip.BandBudget": ["Strip.RowWindow", "Strip.CornerSum"],
    "Strip.ColourRun": ["Strip.StandardRun", "Strip.Label"],
    "Strip.CornerEnd": ["Strip.CornerSum", "Strip.CornerSharp"],
    "Strip.EndBudget": ["Strip.CornerEnd", "Strip.BandBudget"],
    "Strip.FeeGrid": ["Strip.FeeWords", "Strip.RowWindow", "Strip.CornerGrid", "Strip.WordBound"],
    "Strip.Turn": ["Strip.ColourRun", "Strip.PropTrace"],
    "Strip.TurnRow": ["Strip.Turn"],
    "Strip.BandRelease": ["Strip.ColourRun"],
    "Strip.CleanBand": ["Strip.EndBudget", "Strip.FeeGrid", "Strip.ColourRun"],
    "Strip.AnchorCheck": ["Strip.BoardCheck", "Strip.CleanBand", "Strip.FiniteTail"],
    "Strip.AnchorMove": ["Strip.AnchorCheck", "Strip.Turn"],
    "Strip.BandInsert": ["Strip.BandRelease", "Strip.TurnRow"],
    "Strip.TurnEdit": ["Strip.CleanBand", "Strip.BandInsert", "Strip.Pump"],
    "Strip.Plateau": ["Strip.AnchorMove", "Strip.TurnEdit", "Strip.DenseCut"],
    "Strip.ChainRelease": ["Std"],
    "Strip.ChainPanel": ["Strip.ChainRelease", "Strip.TurnRow"],
    "Strip.ChainSurface": ["Strip.ChainPanel", "Strip.BandRelease"],
    "Strip.ChainSplice": ["Strip.ChainSurface"],
    "Strip.ChainGrid": ["Strip.ChainSplice"],
    "Strip.EndTen": ["Strip.FeeWords", "Strip.CornerEnd", "Strip.EndBudget"],
    "Strip.EndTenGrid": ["Strip.EndTen", "Strip.Pump"],
    "Strip.EndTenBudget": ["Strip.EndTenGrid", "Strip.WordBound"],
    "Strip.ForkWindow": ["Strip.CornerCost"],
    "Strip.ForkRelease": ["Strip.ForkWindow", "Strip.CornerGrid", "Strip.ColourRun"],
    "Strip.HeightRamp": ["Std"],
    "Strip.ModSeventeen": ["Strip.EndTenBudget", "Strip.CleanBand"],
    "Strip.PanelRead": ["Strip.ChainPanel", "Strip.Pump"],
    "Strip.RampPath": ["Strip.HeightRamp"],
    "Strip.RampPathWords": ["Strip.RampPath"],
    "Strip.ShortClip": ["Strip.RampPath"],
    "Strip.ShortCurves": ["Strip.RampPath"],
    "Strip.ShortLift": ["Strip.ChainPanel", "Strip.RampPathWords"],
    "Strip.ShortRelease": ["Strip.ChainPanel", "Strip.BandInsert"],
    "Strip.PanelEdit": ["Strip.PanelRead", "Strip.ChainGrid", "Strip.ShortRelease", "Strip.Plateau"],
    "Strip.ShortSplit": ["Strip.RampPath"],
    "Strip.ShortTrail": ["Strip.RampPath"],
    "Strip.ShortBounds": ["Strip.ShortClip", "Strip.ShortCurves", "Strip.ShortTrail", "Strip.ShortSplit"],
    "Strip.ShortTables": ["Strip.ShortBounds"],
    "Strip.ShortWord": ["Strip.ShortTables", "Strip.ShortLift"],
    "Strip.Anchor18": ["Strip.PanelEdit", "Strip.ShortWord", "Strip.Endpoint"],
    "Strip.GapAnchor": ["Strip.Anchor18", "Strip.GapTest"],
    "Strip.SideFork": ["Strip.ForkRelease"],
    "Strip.SixWindow": ["Strip.ForkWindow"],
    "Strip.CrossDefs": ["Strip.SixWindow"],
    "Strip.CrossRules": ["Strip.CrossDefs"],
    "Strip.CrossBool": ["Strip.CrossRules"],
    "Strip.CrossCount": ["Strip.CrossRules", "Strip.CornerGrid"],
    "Strip.CrossLeft": ["Strip.CrossRules"],
    "Strip.CrossRight": ["Strip.CrossRules"],
    "Strip.CrossWindow": ["Strip.CrossCount", "Strip.CrossBool", "Strip.CrossLeft", "Strip.CrossRight"],
    "Strip.TightCap": ["Strip.EndBudget", "Strip.StandardRun"],
    "Strip.EndLedger": ["Strip.SideFork", "Strip.ForkRelease", "Strip.SixWindow", "Strip.TightCap"],
    "Strip.CentreEdge": ["Strip.TightCap", "Strip.EndLedger"],
    "Strip.CrossGrid": ["Strip.CrossDefs", "Strip.EndLedger", "Strip.CentreEdge", "Strip.ForkRelease"],
    "Strip.CrossCap": ["Strip.CrossGrid", "Strip.CrossWindow"],
    "Strip.PeriodForty": ["Strip.Anchor18", "Strip.CrossCap"],
    "Strip.RowTiling": ["Strip.TightCap"],
    "Strip.SixCap": ["Strip.EndLedger"],
    "Strip.SparseRow": ["Strip.RowTiling"],
    "Strip.CornerCap": ["Strip.SparseRow"],
    "Strip.ForkCap": ["Strip.ForkRelease", "Strip.SparseRow"],
    "Strip.WeightSlice": ["Strip.CrossCap", "Strip.Plateau"],
    "Strip.WeightChecks": ["Strip.WeightSlice", "Strip.Anchor18"],
    "Strip.HeightLedger": ["Strip.WeightChecks"],
    "Strip.SharpLedger": ["Strip.ModSeventeen", "Strip.HeightLedger", "Strip.PeriodForty"],
    "Strip": ["Strip.Jump", "Strip.Bridge", "Strip.Resolution", "Strip.Examples", "Strip.Short", "Strip.Medium", "Strip.Tall", "Strip.Large", "Strip.Verified", "Strip.Prune", "Strip.Lower", "Strip.Cells", "Strip.Colouring", "Strip.Degree", "Strip.Grow", "Strip.Cost", "Strip.Sharp", "Strip.Focus", "Strip.Core", "Strip.TwoPalette", "Strip.Tight", "Strip.Ledger", "Strip.Connected", "Strip.Slide", "Strip.Acyclic", "Strip.Branches", "Strip.Label", "Strip.Matching", "Strip.TreeCount", "Strip.Corners", "Strip.Incidence", "Strip.Combining", "Strip.Uniqueness", "Strip.Structural", "Strip.Rays", "Strip.LoanBlock", "Strip.Results", "Strip.Chart", "Strip.Angles", "Strip.CombAccounts", "Strip.Spine", "Strip.Band", "Strip.Shift", "Strip.Allocation", "Strip.Rigidity", "Strip.Ends", "Strip.SideCount", "Strip.Total", "Strip.ReachSide", "Strip.Outward", "Strip.Single", "Strip.DryPay", "Strip.Segments", "Strip.Settlement", "Strip.Eighteen", "Strip.Offsets", "Strip.Endpoint", "Strip.Transfers", "Strip.PairEnd", "Strip.Fees", "Strip.Donors", "Strip.Tile", "Strip.WindowDefs", "Strip.Window", "Strip.LowCost", "Strip.PropTrace", "Strip.Sieve", "Strip.Interior", "Strip.Fifteen", "Strip.TailCut", "Strip.SideFence", "Strip.DenseIndex", "Strip.StateSize", "Strip.CodeBook", "Strip.Exchange", "Strip.SmallKey", "Strip.DenseCut", "Strip.Peak", "Strip.LocalPath", "Strip.PathCap", "Strip.PathComplete", "Strip.FiniteTail", "Strip.Anchors", "Strip.ShortReturn", "Strip.Neutral", "Strip.Residues", "Strip.GapTest", "Strip.BoardCheck", "Strip.CornerCost", "Strip.FeeWords", "Strip.RowLedger", "Strip.UnitRow", "Strip.WordBound", "Strip.CornerGrid", "Strip.CornerSharp", "Strip.CornerSum", "Strip.RowWindow", "Strip.StandardRun", "Strip.BandBudget", "Strip.ColourRun", "Strip.CornerEnd", "Strip.EndBudget", "Strip.FeeGrid", "Strip.Turn", "Strip.TurnRow", "Strip.BandRelease", "Strip.CleanBand", "Strip.AnchorCheck", "Strip.AnchorMove", "Strip.BandInsert", "Strip.TurnEdit", "Strip.Plateau", "Strip.ChainRelease", "Strip.ChainPanel", "Strip.ChainSurface", "Strip.ChainSplice", "Strip.ChainGrid", "Strip.EndTen", "Strip.EndTenGrid", "Strip.EndTenBudget", "Strip.ForkWindow", "Strip.ForkRelease", "Strip.HeightRamp", "Strip.ModSeventeen", "Strip.PanelRead", "Strip.RampPath", "Strip.RampPathWords", "Strip.ShortClip", "Strip.ShortCurves", "Strip.ShortLift", "Strip.ShortRelease", "Strip.PanelEdit", "Strip.ShortSplit", "Strip.ShortTrail", "Strip.ShortBounds", "Strip.ShortTables", "Strip.ShortWord", "Strip.Anchor18", "Strip.GapAnchor", "Strip.SideFork", "Strip.SixWindow", "Strip.CrossDefs", "Strip.CrossRules", "Strip.CrossBool", "Strip.CrossCount", "Strip.CrossLeft", "Strip.CrossRight", "Strip.CrossWindow", "Strip.TightCap", "Strip.EndLedger", "Strip.CentreEdge", "Strip.CrossGrid", "Strip.CrossCap", "Strip.PeriodForty", "Strip.RowTiling", "Strip.SixCap", "Strip.SparseRow", "Strip.CornerCap", "Strip.ForkCap", "Strip.WeightSlice", "Strip.WeightChecks", "Strip.HeightLedger", "Strip.SharpLedger"],
}
PUBLIC = """Strip.Grid.rect_exact
Strip.Grid.maximum_exists
Strip.Grid.optimum_accept
Strip.Grid.optimum_mono
Strip.Boxes.choose
Strip.Pump.uniform
Strip.Pump.convex
Strip.Affine.ofLinearBound
Strip.Affine.increment
Strip.eventual_affine
Strip.gap_affine
Strip.gap_progressions
Strip.small_period
Strip.Cycles.canonical_odd
Strip.grid_periodic
Strip.grid_bounded
Strip.Cycles.gap_period_dvd
Strip.grid_no_common_period
Strip.Concrete.allProfiles
Strip.Concrete.width14_two
Strip.Concrete.width16_two
Strip.Concrete.width14_dvd
Strip.concrete_transfer
Strip.grid_iff
Strip.grid_unique
Strip.Return.blocked
Strip.Return.Cut.forward
Strip.Return.Cut.backward
Strip.Return.cut_iff
Strip.Seam.grid_loop
Strip.Seam.outside
Strip.Seam.inside
Strip.Wide.release_append
Strip.Wide.release_copies
Strip.Wide.all_minimal
Strip.Wide.board_lower
Strip.Widths.template_lower
Strip.Widths.lower15
Strip.Widths.lower18
Strip.Widths.exact15
Strip.Widths.exact18
Strip.Widths.profile15
Strip.Widths.profile18
Strip.Upper.terminal_bound
Strip.Upper.board_potential
Strip.Upper.reject_tail
Strip.Upper.board_cost
Strip.Resolution.sound
Strip.Resolution.refute
Strip.Resolution.forced
Strip.Bridge.threshold18
Strip.Bridge.upper15
Strip.Bridge.upper18
Strip.Bridge.from_scans15
Strip.Bridge.from_scans18
Strip.Drift.descending
Strip.Drift.same
Strip.Drift.construct
Strip.Drift.converse
Strip.Drift.gap_criterion
Strip.Drift.maximum_criterion
Strip.Jump.exchange
Strip.Jump.stable_jump
Strip.Jump.of_nonrise
Strip.Jump.of_threshold
Strip.Jump.criterion
Strip.Jump.positive_ray
Strip.Jump.gap_criterion
Strip.Jump.maximum_criterion
Strip.ThreeRows.fill
Strip.ThreeRows.witness
Strip.Examples.w15b2.realized
Strip.Examples.w15b3.realized
Strip.Examples.w18b2.realized
Strip.Examples.both18
Strip.Examples.lower
Strip.Fixed.actual
Strip.Fixed.run
Strip.Fixed.step
Strip.Fixed.witness
Strip.Short.w15b2h5.realized
Strip.Short.w15b3h5.realized
Strip.Short.w18b2h5.realized
Strip.Short.w18b3h5.realized
Strip.Short.w15b2h7.realized
Strip.Short.w15b3h7.realized
Strip.Short.w18b2h7.realized
Strip.Short.w18b3h7.realized
Strip.Short.w15b2h9.realized
Strip.Short.w15b3h9.realized
Strip.Short.w18b3h9.realized
Strip.Medium.w18b2h11.realized
Strip.Medium.w15b2h13.realized
Strip.Medium.w18b3h15.realized
Strip.Medium.w18b2h17.realized
Strip.Medium.w15b2h19.realized
Strip.Medium.w15b2h21.realized
Strip.Medium.w18b2h23.realized
Strip.Tall.w15b2h35.realized
Strip.Tall.w15b2h41.realized
Strip.Large.w15b2h63.realized
Strip.Verified.fixed15b2
Strip.Verified.fixed15b3
Strip.Verified.fixed18b2
Strip.Verified.fixed18b3
Strip.Verified.inputs
Strip.Verified.profile15
Strip.Verified.profile18
Strip.Cuts.stairs15.cut
Strip.Cuts.three15.cut
Strip.Cuts.three18.cut
Strip.Cuts.comb18r0.cut
Strip.Cuts.comb18r1.cut
Strip.Cuts.comb18r2.cut
Strip.Splice.sound
Strip.Splice.start_sound
Strip.Splice.pre_sound
Strip.Splice.link_sound
Strip.Splice.ready_sound
Strip.Splice.pos_sound
Strip.Splice.any_sound
Strip.Splice.outer_sound
Strip.Splice.middle_sound
Strip.Splice.step
Strip.Prune.changed
Strip.Prune.frame
Strip.Prune.hole
Strip.Stairs.stairs15.certificate
Strip.Stairs.stairs15.template
Strip.Stairs.three15.certificate
Strip.Stairs.three15.template
Strip.Stairs.three18.certificate
Strip.Stairs.three18.template
Strip.Combs.comb18r0.certificate
Strip.Combs.comb18r0.template
Strip.Combs.comb18r1.certificate
Strip.Combs.comb18r1.template
Strip.Combs.comb18r2.certificate
Strip.Combs.comb18r2.template
Strip.Lower.repeats
Strip.Lower.inputs
Strip.Lower.all15
Strip.Lower.all18
Strip.Lower.rate15
Strip.Lower.rate18
Strip.Lower.criterion15
Strip.Lower.criterion18
Strip.Lower.profile15
Strip.Lower.profile18
Strip.Cells.enumerate
Strip.Colouring.unique
Strip.Colouring.nonempty
Strip.Colouring.complete
Strip.Degree.neighbors
Strip.Degree.omit_one
Strip.Degree.card_le
Strip.Grow.component
Strip.Cost.bound
Strip.Cost.upper
Strip.Sharp.thin18
Strip.Sharp.any18
Strip.Sharp.of15
Strip.Sharp.of18
Strip.Focus.reduce15
Strip.Focus.reduce18
Strip.Cost.here
Strip.Cost.outside
Strip.Cost.start
Strip.Core.flip
Strip.Core.apart
Strip.Core.erase_info
Strip.Core.other
Strip.Core.extract
Strip.Core.covered
Strip.TwoPalette.hit
Strip.TwoPalette.exactPair
Strip.TwoPalette.reduce
Strip.Tight.direction
Strip.Tight.slotUnique
Strip.Tight.saturated
Strip.Tight.closed
Strip.Tight.noCorner
Strip.Tight.distinct
Strip.Tight.pins
Strip.Tight.avoidsFrame
Strip.Tight.missing
Strip.Tight.interior
Strip.Ledger.middle_balance
Strip.Ledger.end_balance
Strip.Ledger.total
Strip.Ledger.board
Strip.Ledger.upper18
Strip.Ledger.ceiling18
Strip.Connected.crossing
Strip.Connected.reachable
Strip.Connected.rows
Strip.Connected.cols
Strip.Slide.move
Strip.Slide.rotate
Strip.Acyclic.even
Strip.Acyclic.noRing
Strip.Acyclic.noCycle
Strip.Branches.simple
Strip.Branches.separate
Strip.Branches.branch
Strip.Cells.filtered
Strip.Cells.partition_length
Strip.Label.forced
Strip.Label.reverse
Strip.Label.labels
Strip.Label.partners
Strip.Matching.balance
Strip.Matching.full
Strip.Matching.inner
Strip.Matching.two
Strip.Matching.census
Strip.TreeCount.adjacent_iff
Strip.TreeCount.orientation
Strip.TreeCount.exchange
Strip.TreeCount.twice
Strip.Corners.rim_iff
Strip.Corners.four
Strip.Incidence.localCount
Strip.Incidence.directions
Strip.Incidence.contacts
Strip.Incidence.layout
Strip.Incidence.identity
Strip.Incidence.boundary
Strip.Incidence.sharpen
Strip.Incidence.upper
Strip.Combining.bounds18
Strip.Combining.exact18
Strip.Combining.tail18
Strip.Combining.dvd18
Strip.Uniqueness.rigid
Strip.Uniqueness.unique
Strip.Uniqueness.canonical
Strip.Structural.charge_iff
Strip.Structural.fromLedger
Strip.Structural.strips
Strip.Rays.alternative
Strip.Rays.upper15
Strip.Rays.upper18
Strip.Rays.of15
Strip.Rays.of18
Strip.LoanBlock.balances
Strip.LoanBlock.prepend
Strip.LoanBlock.block
Strip.LoanBlock.iterate
Strip.Results.upper15
Strip.Results.upper18
Strip.Results.alternative15
Strip.Results.alternative18
Strip.Results.bounds18
Strip.Results.exact18
Strip.Results.tail18
Strip.Chart.obtainData
Strip.Chart.third
Strip.Chart.notFrame
Strip.Chart.inner
Strip.Chart.unique
Strip.Chart.pinConflict
Strip.Chart.square
Strip.Chart.parallel
Strip.Chart.forced
Strip.Chart.source
Strip.Chart.spare
Strip.Angles.mem_bends
Strip.Angles.arms
Strip.Angles.opposite
Strip.Angles.fromArms
Strip.Angles.pin
Strip.Angles.separated
Strip.Angles.spare
Strip.Angles.isolated
Strip.Angles.sum
Strip.Angles.cost
Strip.CombAccounts.account0
Strip.CombAccounts.account1
Strip.CombAccounts.account2
Strip.CombAccounts.certificate0
Strip.CombAccounts.certificate1
Strip.CombAccounts.certificate2
Strip.CombAccounts.tight0
Strip.Spine.alternating
Strip.Spine.even
Strip.Band.nextFlip
Strip.Band.nearFlip
Strip.Band.row
Strip.Band.col
Strip.Band.splitTouch
Strip.Band.diffRow
Strip.Band.diffCol
Strip.Band.existsCell
Strip.Band.insideCell
Strip.Band.beyond
Strip.Band.pinNext
Strip.Band.liftCentre
Strip.Band.otherPin
Strip.Shift.turn
Strip.Shift.advance
Strip.Shift.noRun
Strip.Shift.noLink
Strip.Allocation.own
Strip.Rigidity.noFill
Strip.Rigidity.beside
Strip.Rigidity.horizontal
Strip.Rigidity.propagate
Strip.Rigidity.even
Strip.Rigidity.sideTree
Strip.Ends.loose
Strip.Ends.allPins
Strip.Ends.top
Strip.Ends.bottom
Strip.SideCount.repeated
Strip.Total.covers
Strip.Total.size
Strip.Total.bound
Strip.DryPay.beside
Strip.DryPay.pays
Strip.Segments.pays
Strip.Settlement.middle
Strip.Settlement.charge
Strip.Settlement.upper
Strip.Settlement.twoBounds
Strip.Settlement.twoTail
Strip.Settlement.gain
Strip.Eighteen.ceiling
Strip.Eighteen.exactMultiples
Strip.Eighteen.twoError
Strip.Eighteen.twoPeriodic
Strip.Eighteen.gapError
Strip.Eighteen.gapPeriodic
Strip.Eighteen.recurrence
Strip.Widths.subtract15
Strip.Widths.subtract18
Strip.Settlement.grouped
Strip.Settlement.uniform
Strip.Settlement.fifteen
Strip.Offsets.twoBounds
Strip.Offsets.threeBounds
Strip.Offsets.diffBounds
Strip.Offsets.decompose
Strip.Offsets.exact_iff
Strip.Offsets.multiples_iff
Strip.Offsets.shift_iff
Strip.Offsets.step_iff
Strip.Offsets.six_iff
Strip.Offsets.periodic
Strip.Endpoint.criterion
Strip.Endpoint.opposite
Strip.Endpoint.jump
Strip.Endpoint.sufficient
Strip.Endpoint.offsets
Strip.Shift.turnAt
Strip.Shift.forwardBase
Strip.SideCount.overlap
Strip.Outward.block
Strip.ReachSide.extend
Strip.Single.repeated
Strip.Transfers.atLeast
Strip.Transfers.one
Strip.Transfers.two
Strip.Transfers.empty
Strip.Transfers.rescue
Strip.Transfers.crossed
Strip.Transfers.flagFour
Strip.Transfers.flagFive
Strip.Transfers.pairAtLeast
Strip.Transfers.sum
Strip.Transfers.bound
Strip.PairEnd.endPair
Strip.Fees.bound
Strip.Donors.five
Strip.Donors.flag
Strip.Tile.x_all
Strip.Tile.u_all
Strip.Tile.x_iff
Strip.Tile.u_iff
Strip.Tile.good
Strip.Tile.horizontal
Strip.Tile.vertical
Strip.Tile.west
Strip.Tile.east
Strip.Tile.north
Strip.Tile.south
Strip.Tile.above
Strip.Tile.below
Strip.Tile.northParallel
Strip.Tile.southParallel
Strip.Window.cut
Strip.Window.feature
Strip.Window.line_of
Strip.Window.stack_of
Strip.Window.rimN_of
Strip.Window.rimS_of
Strip.Window.side_of
Strip.Window.top_of
Strip.Window.bot_of
Strip.Window.runN_of
Strip.Window.runS_of
Strip.Window.backed_of
Strip.Window.defect_of
Strip.Window.fromBoard
Strip.LowCost.low
Strip.Sieve.offer
Strip.Interior.paid
Strip.Fifteen.grouped
Strip.Fifteen.ceiling
Strip.Fifteen.twoError
Strip.Fifteen.twoPeriodic
Strip.Fifteen.threeError
Strip.Fifteen.threePeriodic
Strip.Fifteen.gapError
Strip.Fifteen.gapPeriodic
Strip.Fifteen.rates
Strip.Fifteen.diverges
Strip.Fifteen.recurrence
Strip.TailCut.layers
Strip.TailCut.prefixBound
Strip.TailCut.finishBound
Strip.TailCut.two
Strip.TailCut.repeatMap
Strip.TailCut.noHit
Strip.TailCut.three
Strip.TailCut.exact
Strip.TailCut.exceptional
Strip.TailCut.profile
Strip.TailCut.periods
Strip.SideFence.exclude
Strip.SideFence.clear
Strip.SideFence.step
Strip.DenseIndex.dense
Strip.StateSize.splitCount
Strip.StateSize.rowCount
Strip.StateSize.rows
Strip.CodeBook.product
Strip.CodeBook.pairs
Strip.CodeBook.indexed
Strip.Exchange.join
Strip.Exchange.fits
Strip.Exchange.mark
Strip.Exchange.disjoint
Strip.Exchange.hybrid
Strip.SmallKey.keys
Strip.DenseCut.extend
Strip.DenseCut.split
Strip.Peak.codeCount
Strip.Peak.bounded
Strip.Peak.density
Strip.Peak.balance
Strip.Peak.peak
Strip.LocalPath.cross
Strip.LocalPath.build
Strip.LocalPath.Path.front
Strip.LocalPath.Path.back
Strip.LocalPath.Path.split
Strip.LocalPath.sound
Strip.LocalPath.exact_iff
Strip.PathCap.follow
Strip.PathCap.bound
Strip.PathCap.two
Strip.PathCap.three
Strip.PathComplete.complete
Strip.PathComplete.criterion
Strip.PathComplete.two_iff
Strip.PathComplete.three_iff
Strip.FiniteTail.reduction
Strip.FiniteTail.sharp
Strip.FiniteTail.finite_iff
Strip.FiniteTail.localTest
Strip.FiniteTail.tables_iff
Strip.FiniteTail.fromScans
Strip.FiniteTail.exact
Strip.FiniteTail.exceptional
Strip.FiniteTail.profile
Strip.FiniteTail.periods
Strip.FiniteTail.viaTables
Strip.DenseIndex.after
Strip.Anchors.take
Strip.Anchors.preserve
Strip.Anchors.plus
Strip.Anchors.changeMass
Strip.Anchors.changeLen
Strip.Anchors.best
Strip.Anchors.choose
Strip.Anchors.rangeCut
Strip.Anchors.equal
Strip.Anchors.tags
Strip.ShortReturn.increase
Strip.ShortReturn.recovery
Strip.ShortReturn.rich
Strip.ShortReturn.findPair
Strip.Neutral.first
Strip.Neutral.Loop.small
Strip.Neutral.insert
Strip.Neutral.pump
Strip.Neutral.smaller
Strip.Neutral.reach
Strip.Neutral.seed
Strip.Residues.early
Strip.Residues.large
Strip.Residues.monotone
Strip.Residues.realise
Strip.Residues.attain
Strip.Residues.sample
Strip.Residues.clock_pos
Strip.Residues.divides
Strip.Residues.period_pos
Strip.Residues.period_six
Strip.Residues.period_even
Strip.Residues.move
Strip.Residues.same
Strip.Residues.arithmetic
Strip.Residues.result
Strip.Residues.error_same
Strip.Residues.periodic
Strip.GapTest.fold
Strip.GapTest.criterion
Strip.GapTest.iff_periods
Strip.DenseCut.splitAfter
Strip.BoardCheck.every_iff
Strip.BoardCheck.someFull_iff
Strip.BoardCheck.possible_iff
Strip.BoardCheck.finish_iff
Strip.BoardCheck.edits_iff
Strip.BoardCheck.singles_iff
Strip.BoardCheck.palettes_iff
Strip.BoardCheck.budget_iff
Strip.BoardCheck.minimal_iff
Strip.BoardCheck.boards_iff
Strip.BoardCheck.empty_iff
Strip.BoardCheck.controls
Strip.CornerCost.corner
Strip.FeeWords.reject000020000
Strip.FeeWords.reject0000110000
Strip.FeeWords.reject000010100
Strip.FeeWords.reject00010010
Strip.FeeWords.reject0001011000
Strip.FeeWords.reject0001001100
Strip.FeeWords.reject0010101000
Strip.FeeWords.reject000100200
Strip.RowLedger.seen
Strip.RowLedger.bit
Strip.RowLedger.present
Strip.RowLedger.outside
Strip.RowLedger.four
Strip.RowLedger.fee_le
Strip.RowLedger.supported
Strip.RowLedger.unsupported
Strip.RowLedger.sum_eq
Strip.RowLedger.identity
Strip.RowLedger.heavy18
Strip.RowLedger.heavy15
Strip.RowLedger.clean
Strip.RowLedger.small
Strip.RowLedger.unit
Strip.RowLedger.size
Strip.RowLedger.treeNeed
Strip.RowLedger.angleOfEdge
Strip.RowLedger.separate
Strip.UnitRow.not_one18
Strip.UnitRow.not_one15
Strip.WordBound.ok8
Strip.WordBound.ok17
Strip.WordBound.run
Strip.CornerGrid.localRules
Strip.CornerGrid.credit
Strip.CornerGrid.lower
Strip.CornerSharp.tight
Strip.CornerSum.cols
Strip.CornerSum.pair
Strip.CornerSum.endBound
Strip.CornerSum.splitRows
Strip.CornerSum.reserve
Strip.CornerSum.cap
Strip.CornerSum.upper
Strip.RowWindow.atCol
Strip.RowWindow.bits
Strip.RowWindow.edge
Strip.RowWindow.full
Strip.RowWindow.need
Strip.RowWindow.maxFull
Strip.RowWindow.maxOuter
Strip.RowWindow.spaced
Strip.RowWindow.side
Strip.RowWindow.window
Strip.RowWindow.site
Strip.RowWindow.charge_eq
Strip.RowWindow.noOne18
Strip.RowWindow.noOne15
Strip.RowWindow.violation18
Strip.RowWindow.violation15
Strip.StandardRun.triple
Strip.StandardRun.propagate
Strip.StandardRun.five15
Strip.StandardRun.five18
Strip.StandardRun.six18
Strip.StandardRun.subFive
Strip.StandardRun.run18
Strip.StandardRun.run15
Strip.StandardRun.fiveOrFees18
Strip.BandBudget.head
Strip.BandBudget.split
Strip.BandBudget.first
Strip.BandBudget.count
Strip.BandBudget.lengthBound
Strip.BandBudget.run
Strip.BandBudget.run8
Strip.BandBudget.run17
Strip.BandBudget.actual
Strip.BandBudget.actual8
Strip.BandBudget.actual17
Strip.BandBudget.violation
Strip.ColourRun.missing
Strip.ColourRun.obtainColours
Strip.ColourRun.band18
Strip.ColourRun.band15
Strip.ColourRun.placed
Strip.ColourRun.avoid
Strip.ColourRun.tree
Strip.ColourRun.pin
Strip.ColourRun.insideRow
Strip.ColourRun.flanks
Strip.ColourRun.four
Strip.ColourRun.off
Strip.ColourRun.alternating
Strip.ColourRun.joint
Strip.ColourRun.phase
Strip.ColourRun.along
Strip.ColourRun.across
Strip.ColourRun.freeze
Strip.ColourRun.leftFrame
Strip.ColourRun.rightFrame
Strip.ColourRun.sides
Strip.ColourRun.terminal
Strip.ColourRun.word
Strip.ColourRun.extract18
Strip.ColourRun.extract15
Strip.CornerEnd.payFour
Strip.CornerEnd.noBend
Strip.CornerEnd.boundary
Strip.EndBudget.add
Strip.EndBudget.choose
Strip.EndBudget.trim
Strip.FeeGrid.safe
Strip.Turn.position
Strip.TurnRow.putL
Strip.TurnRow.putC
Strip.TurnRow.putR
Strip.TurnRow.cols
Strip.TurnRow.partialEdge
Strip.BandRelease.release
Strip.BandRelease.spare
Strip.BandRelease.one
Strip.BandRelease.minimal
Strip.BandRelease.restore
Strip.BandRelease.clearBand
Strip.BandRelease.neighbours
Strip.BandRelease.oldOutside
Strip.CleanBand.interval
Strip.CleanBand.extract
Strip.CleanBand.eight
Strip.CleanBand.seventeen
Strip.AnchorCheck.inventory
Strip.AnchorCheck.height
Strip.AnchorCheck.bracket
Strip.AnchorCheck.check_iff
Strip.AnchorCheck.exact_iff
Strip.AnchorCheck.tests_iff
Strip.AnchorCheck.all38
Strip.AnchorCheck.fewer
Strip.AnchorMove.ready
Strip.AnchorMove.available
Strip.AnchorMove.transport
Strip.AnchorMove.propagate
Strip.AnchorMove.two_iff
Strip.AnchorMove.finite
Strip.AnchorMove.route38
Strip.AnchorMove.route28
Strip.AnchorMove.periods
Strip.BandInsert.rowEq
Strip.BandInsert.grow
Strip.BandInsert.armL
Strip.BandInsert.armR
Strip.BandInsert.classify
Strip.BandInsert.original
Strip.BandInsert.inBand
Strip.BandInsert.centre
Strip.BandInsert.marked
Strip.BandInsert.aboveBelow
Strip.BandInsert.room
Strip.BandInsert.missing
Strip.BandInsert.releaseArm
Strip.BandInsert.internal
Strip.BandInsert.minimal
Strip.BandInsert.external
Strip.BandInsert.combine
Strip.TurnEdit.transfer
Strip.TurnEdit.context
Strip.TurnEdit.locate
Strip.TurnEdit.palette
Strip.TurnEdit.sizes
Strip.TurnEdit.insert
Strip.TurnEdit.grow
Strip.Plateau.range
Strip.Plateau.step
Strip.Plateau.monotone
Strip.Plateau.properties
Strip.Plateau.maximum
Strip.Plateau.constant
Strip.Plateau.tail
Strip.Plateau.zero
Strip.Plateau.down
Strip.Plateau.through127
Strip.Plateau.local_iff
Strip.Plateau.global_iff
Strip.Plateau.original
Strip.Plateau.reduction
Strip.Plateau.periods
Strip.Plateau.contract
Strip.WordBound.lengthBound
Strip.WordBound.okSharp
Strip.ChainRelease.forcedRight
Strip.ChainRelease.forcedLeft
Strip.ChainRelease.switchAt
Strip.ChainRelease.exact_iff
Strip.ChainRelease.transfer
Strip.ChainRelease.complement
Strip.ChainRelease.completes_iff
Strip.ChainRelease.other_eq
Strip.ChainRelease.same_adjacent
Strip.ChainRelease.varied_iff
Strip.ChainRelease.transferPins
Strip.ChainRelease.labels
Strip.ChainRelease.transferAlternating
Strip.ChainRelease.decode_step
Strip.ChainRelease.decoded
Strip.ChainRelease.moves_iff
Strip.ChainRelease.transferLift
Strip.ChainPanel.loc
Strip.ChainGrid.liveAway
Strip.ChainGrid.liveL
Strip.ChainGrid.liveR
Strip.ChainGrid.liveC
Strip.ChainGrid.full
Strip.ChainGrid.skip
Strip.ChainGrid.here
Strip.ChainGrid.insidePin
Strip.ChainGrid.read
Strip.ChainGrid.side
Strip.ChainGrid.paths
Strip.ChainGrid.inverse
Strip.ChainGrid.retrieve
Strip.ChainGrid.splice
Strip.ChainGrid.ordinary
Strip.ChainGrid.external
Strip.ChainGrid.omitPath
Strip.ChainGrid.transfer
Strip.EndTen.sharp
Strip.EndTenGrid.real
Strip.EndTenGrid.unite
Strip.EndTenGrid.first
Strip.EndTenBudget.choose
Strip.EndTenBudget.trim
Strip.ForkWindow.result
Strip.ForkRelease.allStarts
Strip.ForkRelease.forbid
Strip.ModSeventeen.certificate
Strip.ModSeventeen.lengthBound
Strip.ModSeventeen.narrow
Strip.ModSeventeen.paid
Strip.ModSeventeen.seventeen
Strip.PanelRead.phaseAt
Strip.PanelRead.valid
Strip.PanelRead.segment
Strip.PanelRead.split
Strip.PanelRead.pins
Strip.PanelRead.mass
Strip.PanelRead.absent
Strip.PanelRead.palette
Strip.ShortClip.clip
Strip.ShortCurves.sound
Strip.ShortLift.transport
Strip.ShortRelease.original
Strip.ShortRelease.internal
Strip.PanelEdit.replace
Strip.PanelEdit.shorten
Strip.PanelEdit.surgery
Strip.PanelEdit.recurrence
Strip.PanelEdit.anchor
Strip.PanelEdit.grid38
Strip.PanelEdit.both
Strip.ShortSplit.flat
Strip.ShortSplit.moving
Strip.ShortSplit.shorten
Strip.ShortSplit.assemble
Strip.ShortTrail.sound
Strip.ShortBounds.endpoints
Strip.ShortBounds.useLeaf
Strip.ShortBounds.applyEntry
Strip.ShortBounds.rephase
Strip.ShortBounds.mask
Strip.ShortBounds.core
Strip.ShortWord.verified
Strip.ShortWord.contract
Strip.ShortWord.shorten
Strip.ShortWord.controls
Strip.Anchor18.localRule
Strip.Anchor18.shrink
Strip.Anchor18.surgery38
Strip.Anchor18.recurrence
Strip.Anchor18.anchor
Strip.Anchor18.grid38
Strip.Anchor18.both
Strip.Anchor18.grid28
Strip.Anchor18.periods
Strip.Anchor18.step_iff
Strip.Anchor18.criterion
Strip.GapAnchor.third
Strip.GapAnchor.constant
Strip.GapAnchor.thirdTail
Strip.GapAnchor.necessary
Strip.GapAnchor.flat
Strip.GapAnchor.step
Strip.GapAnchor.profile
Strip.GapAnchor.periods
Strip.SideFork.forbid
Strip.SixWindow.result
Strip.CrossWindow.balanced
Strip.CrossWindow.sum
Strip.CrossWindow.count
Strip.CrossWindow.convert
Strip.CrossWindow.leftHeavy
Strip.CrossWindow.rightHeavy
Strip.CrossWindow.bound
Strip.TightCap.add
Strip.TightCap.horizontal
Strip.TightCap.covered
Strip.TightCap.coverVer
Strip.TightCap.localBound
Strip.TightCap.swapSum
Strip.TightCap.turns
Strip.TightCap.extremities
Strip.TightCap.cost
Strip.TightCap.upper
Strip.EndLedger.vertical
Strip.EndLedger.noBlock
Strip.EndLedger.budget
Strip.EndLedger.near
Strip.EndLedger.sumCount
Strip.EndLedger.within
Strip.EndLedger.xhor
Strip.EndLedger.emptyBends
Strip.EndLedger.arithmetic
Strip.EndLedger.edgeFee
Strip.EndLedger.cornerCost
Strip.EndLedger.endLower
Strip.EndLedger.splitRows
Strip.EndLedger.middle
Strip.EndLedger.endUpper
Strip.CentreEdge.noMiddle
Strip.CentreEdge.cross
Strip.CrossGrid.limited
Strip.CrossGrid.read
Strip.CrossGrid.cheapWindow
Strip.CrossCap.cost
Strip.CrossCap.upper
Strip.PeriodForty.twoFormula
Strip.PeriodForty.exceptional
Strip.PeriodForty.profile
Strip.PeriodForty.periods
Strip.RowTiling.tiles
Strip.SixCap.cost
Strip.SixCap.upper
Strip.SparseRow.standard
Strip.SparseRow.run
Strip.CornerCap.costOfColumns
Strip.CornerCap.cost
Strip.CornerCap.upper
Strip.ForkCap.cost
Strip.ForkCap.upper
Strip.WeightSlice.find
Strip.WeightSlice.step
Strip.WeightSlice.reach
Strip.WeightSlice.two
Strip.WeightSlice.checkAt
Strip.WeightChecks.inventory
Strip.WeightChecks.member
Strip.WeightChecks.test_iff
Strip.WeightChecks.top
Strip.WeightChecks.exact38
Strip.WeightChecks.formula
Strip.WeightChecks.periods
Strip.HeightLedger.inventory
Strip.HeightLedger.certified
Strip.HeightLedger.local_iff
Strip.HeightLedger.complete
Strip.HeightLedger.allHeights
Strip.HeightLedger.periods
Strip.SharpLedger.shorten
Strip.SharpLedger.recurrence
Strip.SharpLedger.find
Strip.SharpLedger.step
Strip.SharpLedger.reach
Strip.SharpLedger.inventory
Strip.SharpLedger.member
Strip.SharpLedger.formula
Strip.SharpLedger.complete
Strip.SharpLedger.tail
Strip.SharpLedger.periods""".split()

# Each query is still a literal Lean command. Round-robin distribution
# spreads the deep transitive dependencies across independent files.
AUDITS = {f"Strip.Audit{i}": PUBLIC[i::8] for i in range(8)}
DEPENDENCIES.update({name: ["Strip"] for name in AUDITS})
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
# This lexical guard is deliberately conservative. The transitive
# dependency report emitted by Lean is the check of the proof terms.
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|axioms(?!\s+Strip\.)|native_decide|sorryAx|"
    r"unsafe|extern|opaque|implemented_by|run_tac|run_cmd|elab|macro|"
    r"trustCompiler|ofReduceBool|ofReduceNat)\b|#eval|#reduce"
)


def require(ok: bool, message: str) -> None:
    """Raise even when Python assertion optimization is enabled."""
    if not ok:
        raise ValueError(message)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def screen(name: str, source: str) -> None:
    """Check declared imports, prohibited constructs and audit queries."""
    match = FORBIDDEN.search(source)
    if match:
        raise ValueError(f"{name} contains {match.group()}")
    imports = re.findall(r"(?m)^import (.*)$", source)
    require(imports == DEPENDENCIES[name], f"unexpected imports in {name}")
    queries = re.findall(r"(?m)^#print axioms (\S+)$", source)
    require(queries == AUDITS.get(name, []), "unexpected audit queries")


def snapshot() -> tuple[dict, dict]:
    """Freeze the source bytes before compiling, including the checker."""
    sources, hashes = {}, {}
    flat = [q for batch in AUDITS.values() for q in batch]
    require(len(set(PUBLIC)) == len(PUBLIC) and sorted(flat) == sorted(PUBLIC),
            "each audit declaration must occur exactly once")
    declared = {name.replace(".", "/") + ".lean" for name in DEPENDENCIES}
    actual = {path.relative_to(ROOT).as_posix()
              for path in [*ROOT.glob("*.lean"), *(ROOT / "Strip").rglob("*.lean")]}
    require(declared == actual, f"incorrect source inventory: {declared ^ actual}")
    for name, imports in DEPENDENCIES.items():
        require(all(dep in ("Std", "Lean") or dep in sources for dep in imports),
                f"dependency missing or out of order in {name}")
        path = name.replace(".", "/") + ".lean"
        data = (ROOT / path).read_bytes()
        screen(name, data.decode("utf-8"))
        sources[name] = (path, data)
        hashes[path] = digest(data)
    for path in ["lean-toolchain", "lakefile.toml", "check.py", "verify-mac.sh", "PLAN.md"]:
        hashes[path] = digest((ROOT / path).read_bytes())
    require((ROOT / "lean-toolchain").read_text().strip() ==
            f"leanprover/lean4:v{VERSION}", "unexpected toolchain")
    rejected = []
    for text in ["theorem hole : False := by sorry", "axiom cheat : False",
                 "example : True := by native_decide"]:
        try:
            screen("Strip", sources["Strip"][1].decode() + "\n" + text)
        except ValueError:
            rejected.append(text.split()[-1])
    require(len(rejected) == 3, "source guard failed a negative control")
    return sources, {"sha256": hashes, "rejected_negative_controls": len(rejected),
                     "audit_queries": len(PUBLIC), "source_screen": "pass",
                     "lean_version_requested": VERSION, "kernel": "not_run"}


def read_axioms(stdout: str) -> dict:
    """Reject absent declarations, unexpected dependencies and placeholders."""
    result = {}
    for name in PUBLIC:
        key = re.escape("'" + name + "'")
        dep = re.search(key + r" depends on axioms:\s*\[([^\]]*)\]", stdout)
        if dep:
            used = {x.strip() for x in dep.group(1).split(",") if x.strip()}
        else:
            require(bool(re.search(key + r" does not depend on any axioms", stdout)),
                    f"missing axiom output for {name}")
            used = set()
        require(used <= STANDARD, f"unexpected axiom for {name}: {used - STANDARD}")
        result[name] = sorted(used)
    return result


def compile_all(compiler: str, sources: dict, report: dict) -> None:
    """Use an empty module directory and rebuild the full local dependency DAG."""
    exe = shutil.which(compiler)
    if not exe:
        raise RuntimeError(f"Lean {VERSION} is required for kernel validation")
    # Resolve the elan shim in the directory containing the pinned toolchain.
    exe = os.path.abspath(exe)
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    version = subprocess.check_output([exe, "--version"], cwd=ROOT, env=env,
                                      text=True, timeout=600).strip()
    require(bool(re.search(r"\bversion " + re.escape(VERSION) + r"(?=[,\s)]|$)",
                           version)), "unexpected Lean version " + version)
    report["compiler"] = version
    report["built"] = []
    with tempfile.TemporaryDirectory(prefix="framed-strip-") as tmp:
        base = Path(tmp).resolve()
        (base / "Strip").mkdir()
        (base / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
        env["LEAN_PATH"] = str(base)

        def build(name: str) -> tuple[bool, str]:
            """Each module has its own output and a bounded execution time."""
            filename, data = sources[name]
            (base / filename).write_bytes(data)
            output = filename[:-5] + ".olean"
            print(f"Building {name}", flush=True)
            proc = subprocess.run([exe, "-DwarningAsError=true", "-s", "65536",
                                   "-o", output, filename], cwd=base, env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, timeout=1500 if name in AUDITS else 600)
            ok = proc.returncode == 0 and (base / output).is_file() and "sorry" not in proc.stdout
            return ok, proc.stdout

        # Every audit module imports the root, so no query can run
        # before the complete proof library has passed. Any failed
        # process or missing query prevents a report of success.
        outputs = {}
        pending = list(sources)
        running = {}
        done = {"Lean", "Std"}
        workers = min(4, max(1, os.cpu_count() or 1))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            while pending or running:
                for name in list(pending):
                    if len(running) == workers:
                        break
                    if all(dep in done for dep in DEPENDENCIES[name]):
                        pending.remove(name)
                        running[pool.submit(build, name)] = name
                require(bool(running), "stalled dependency graph")
                completed, _ = wait(running, return_when=FIRST_COMPLETED)
                for task in completed:
                    name = running.pop(task)
                    ok, out = task.result()
                    print(out if ok else out[:12000], end="", flush=True)
                    require(ok, f"Lean failed for {name}")
                    if name in AUDITS:
                        outputs[name] = out
                    done.add(name)
        require(done == set(sources) | {"Lean", "Std"}, "incomplete module build")
        require(set(outputs) == set(AUDITS), "missing audit module")
        report["axioms"] = read_axioms("\n".join(outputs[name] for name in AUDITS))
        report["built"] = [name for name in sources if name in done]
    require(snapshot()[1]["sha256"] == report["sha256"], "sources changed during build")
    report["kernel"] = "pass"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--audit-only", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.output and args.output.exists():
        parser.error("refusing to overwrite a frozen report")
    sources, report = snapshot()
    if not args.audit_only:
        compile_all(args.lean, sources, report)
    payload = json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if args.output:
        with args.output.open("x", encoding="utf-8") as out:
            out.write(payload)
    print(payload, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
