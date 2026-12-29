import Strip.Jump
import Strip.Bridge
import Strip.Resolution
import Strip.Examples
import Strip.Short
import Strip.Medium
import Strip.Tall
import Strip.Large
import Strip.Verified
import Strip.Prune
import Strip.Lower
import Strip.Cells
import Strip.Colouring
import Strip.Degree
import Strip.Grow
import Strip.Cost
import Strip.Sharp
import Strip.Focus
import Strip.Core
import Strip.TwoPalette
import Strip.Tight
import Strip.Ledger
import Strip.Connected
import Strip.Slide
import Strip.Acyclic
import Strip.Branches
import Strip.Label
import Strip.Matching
import Strip.TreeCount
import Strip.Corners
import Strip.Incidence
import Strip.Combining
import Strip.Uniqueness
import Strip.Structural
import Strip.Rays
import Strip.LoanBlock
import Strip.Results
import Strip.Chart
import Strip.Angles
import Strip.CombAccounts
import Strip.Spine
import Strip.Band
import Strip.Shift
import Strip.Allocation
import Strip.Rigidity
import Strip.Ends
import Strip.SideCount
import Strip.Total
import Strip.ReachSide
import Strip.Outward
import Strip.Single
import Strip.DryPay
import Strip.Segments
import Strip.Settlement
import Strip.Eighteen
import Strip.Offsets
import Strip.Endpoint
import Strip.Transfers
import Strip.PairEnd
import Strip.Fees
import Strip.Donors
import Strip.Tile
import Strip.WindowDefs
import Strip.Window
import Strip.LowCost
import Strip.PropTrace
import Strip.Sieve
import Strip.Interior
import Strip.Fifteen
import Strip.TailCut
import Strip.SideFence
import Strip.DenseIndex
import Strip.StateSize
import Strip.CodeBook
import Strip.Exchange
import Strip.SmallKey
import Strip.DenseCut
import Strip.Peak
import Strip.LocalPath
import Strip.PathCap
import Strip.PathComplete
import Strip.FiniteTail
import Strip.Anchors
import Strip.ShortReturn
import Strip.Neutral
import Strip.Residues
import Strip.GapTest
import Strip.BoardCheck
import Strip.CornerCost
import Strip.FeeWords
import Strip.RowLedger
import Strip.UnitRow
import Strip.WordBound
import Strip.CornerGrid
import Strip.CornerSharp
import Strip.CornerSum
import Strip.RowWindow
import Strip.StandardRun
import Strip.BandBudget
import Strip.ColourRun
import Strip.CornerEnd
import Strip.EndBudget
import Strip.FeeGrid
import Strip.Turn
import Strip.TurnRow
import Strip.BandRelease
import Strip.CleanBand
import Strip.AnchorCheck
import Strip.AnchorMove
import Strip.BandInsert
import Strip.TurnEdit
import Strip.Plateau
import Strip.LastFailure

/- Public results audited by check.py, including transitive dependencies. -/
#print axioms Strip.Grid.rect_exact
#print axioms Strip.Grid.maximum_exists
#print axioms Strip.Grid.optimum_accept
#print axioms Strip.Grid.optimum_mono
#print axioms Strip.Boxes.choose
#print axioms Strip.Pump.uniform
#print axioms Strip.Pump.convex
#print axioms Strip.Affine.ofLinearBound
#print axioms Strip.Affine.increment
#print axioms Strip.eventual_affine
#print axioms Strip.gap_affine
#print axioms Strip.gap_progressions
#print axioms Strip.small_period
#print axioms Strip.Cycles.canonical_odd
#print axioms Strip.grid_periodic
#print axioms Strip.grid_bounded
#print axioms Strip.Cycles.gap_period_dvd
#print axioms Strip.grid_no_common_period
#print axioms Strip.Concrete.allProfiles
#print axioms Strip.Concrete.width14_two
#print axioms Strip.Concrete.width16_two
#print axioms Strip.Concrete.width14_dvd
#print axioms Strip.concrete_transfer
#print axioms Strip.grid_iff
#print axioms Strip.grid_unique
#print axioms Strip.Return.blocked
#print axioms Strip.Return.Cut.forward
#print axioms Strip.Return.Cut.backward
#print axioms Strip.Return.cut_iff
#print axioms Strip.Seam.grid_loop
#print axioms Strip.Seam.outside
#print axioms Strip.Seam.inside
#print axioms Strip.Wide.release_append
#print axioms Strip.Wide.release_copies
#print axioms Strip.Wide.all_minimal
#print axioms Strip.Wide.board_lower
#print axioms Strip.Widths.template_lower
#print axioms Strip.Widths.lower15
#print axioms Strip.Widths.lower18
#print axioms Strip.Widths.exact15
#print axioms Strip.Widths.exact18
#print axioms Strip.Widths.profile15
#print axioms Strip.Widths.profile18
#print axioms Strip.Upper.terminal_bound
#print axioms Strip.Upper.board_potential
#print axioms Strip.Upper.reject_tail
#print axioms Strip.Upper.board_cost
#print axioms Strip.Resolution.sound
#print axioms Strip.Resolution.refute
#print axioms Strip.Resolution.forced
#print axioms Strip.Bridge.threshold18
#print axioms Strip.Bridge.upper15
#print axioms Strip.Bridge.upper18
#print axioms Strip.Bridge.from_scans15
#print axioms Strip.Bridge.from_scans18
#print axioms Strip.Drift.descending
#print axioms Strip.Drift.same
#print axioms Strip.Drift.construct
#print axioms Strip.Drift.converse
#print axioms Strip.Drift.gap_criterion
#print axioms Strip.Drift.maximum_criterion
#print axioms Strip.Jump.exchange
#print axioms Strip.Jump.stable_jump
#print axioms Strip.Jump.of_nonrise
#print axioms Strip.Jump.of_threshold
#print axioms Strip.Jump.criterion
#print axioms Strip.Jump.positive_ray
#print axioms Strip.Jump.gap_criterion
#print axioms Strip.Jump.maximum_criterion
#print axioms Strip.ThreeRows.fill
#print axioms Strip.ThreeRows.witness
#print axioms Strip.Examples.w15b2.realized
#print axioms Strip.Examples.w15b3.realized
#print axioms Strip.Examples.w18b2.realized
#print axioms Strip.Examples.both18
#print axioms Strip.Examples.lower
#print axioms Strip.Fixed.actual
#print axioms Strip.Fixed.run
#print axioms Strip.Fixed.step
#print axioms Strip.Fixed.witness
#print axioms Strip.Short.w15b2h5.realized
#print axioms Strip.Short.w15b3h5.realized
#print axioms Strip.Short.w18b2h5.realized
#print axioms Strip.Short.w18b3h5.realized
#print axioms Strip.Short.w15b2h7.realized
#print axioms Strip.Short.w15b3h7.realized
#print axioms Strip.Short.w18b2h7.realized
#print axioms Strip.Short.w18b3h7.realized
#print axioms Strip.Short.w15b2h9.realized
#print axioms Strip.Short.w15b3h9.realized
#print axioms Strip.Short.w18b3h9.realized
#print axioms Strip.Medium.w18b2h11.realized
#print axioms Strip.Medium.w15b2h13.realized
#print axioms Strip.Medium.w18b3h15.realized
#print axioms Strip.Medium.w18b2h17.realized
#print axioms Strip.Medium.w15b2h19.realized
#print axioms Strip.Medium.w15b2h21.realized
#print axioms Strip.Medium.w18b2h23.realized
#print axioms Strip.Tall.w15b2h35.realized
#print axioms Strip.Tall.w15b2h41.realized
#print axioms Strip.Large.w15b2h63.realized
#print axioms Strip.Verified.fixed15b2
#print axioms Strip.Verified.fixed15b3
#print axioms Strip.Verified.fixed18b2
#print axioms Strip.Verified.fixed18b3
#print axioms Strip.Verified.inputs
#print axioms Strip.Verified.profile15
#print axioms Strip.Verified.profile18
#print axioms Strip.Cuts.stairs15.cut
#print axioms Strip.Cuts.three15.cut
#print axioms Strip.Cuts.three18.cut
#print axioms Strip.Cuts.comb18r0.cut
#print axioms Strip.Cuts.comb18r1.cut
#print axioms Strip.Cuts.comb18r2.cut
#print axioms Strip.Splice.sound
#print axioms Strip.Splice.start_sound
#print axioms Strip.Splice.pre_sound
#print axioms Strip.Splice.link_sound
#print axioms Strip.Splice.ready_sound
#print axioms Strip.Splice.pos_sound
#print axioms Strip.Splice.any_sound
#print axioms Strip.Splice.outer_sound
#print axioms Strip.Splice.middle_sound
#print axioms Strip.Splice.step
#print axioms Strip.Prune.changed
#print axioms Strip.Prune.frame
#print axioms Strip.Prune.hole
#print axioms Strip.Stairs.stairs15.certificate
#print axioms Strip.Stairs.stairs15.template
#print axioms Strip.Stairs.three15.certificate
#print axioms Strip.Stairs.three15.template
#print axioms Strip.Stairs.three18.certificate
#print axioms Strip.Stairs.three18.template
#print axioms Strip.Combs.comb18r0.certificate
#print axioms Strip.Combs.comb18r0.template
#print axioms Strip.Combs.comb18r1.certificate
#print axioms Strip.Combs.comb18r1.template
#print axioms Strip.Combs.comb18r2.certificate
#print axioms Strip.Combs.comb18r2.template
#print axioms Strip.Lower.repeats
#print axioms Strip.Lower.inputs
#print axioms Strip.Lower.all15
#print axioms Strip.Lower.all18
#print axioms Strip.Lower.rate15
#print axioms Strip.Lower.rate18
#print axioms Strip.Lower.criterion15
#print axioms Strip.Lower.criterion18
#print axioms Strip.Lower.profile15
#print axioms Strip.Lower.profile18
#print axioms Strip.Cells.enumerate
#print axioms Strip.Colouring.unique
#print axioms Strip.Colouring.nonempty
#print axioms Strip.Colouring.complete
#print axioms Strip.Degree.neighbors
#print axioms Strip.Degree.omit_one
#print axioms Strip.Degree.card_le
#print axioms Strip.Grow.component
#print axioms Strip.Cost.bound
#print axioms Strip.Cost.upper
#print axioms Strip.Sharp.thin18
#print axioms Strip.Sharp.any18
#print axioms Strip.Sharp.of15
#print axioms Strip.Sharp.of18
#print axioms Strip.Focus.reduce15
#print axioms Strip.Focus.reduce18
#print axioms Strip.Cost.here
#print axioms Strip.Cost.outside
#print axioms Strip.Cost.start
#print axioms Strip.Core.flip
#print axioms Strip.Core.apart
#print axioms Strip.Core.erase_info
#print axioms Strip.Core.other
#print axioms Strip.Core.extract
#print axioms Strip.Core.covered
#print axioms Strip.TwoPalette.hit
#print axioms Strip.TwoPalette.exactPair
#print axioms Strip.TwoPalette.reduce
#print axioms Strip.Tight.direction
#print axioms Strip.Tight.slotUnique
#print axioms Strip.Tight.saturated
#print axioms Strip.Tight.closed
#print axioms Strip.Tight.noCorner
#print axioms Strip.Tight.distinct
#print axioms Strip.Tight.pins
#print axioms Strip.Tight.avoidsFrame
#print axioms Strip.Tight.missing
#print axioms Strip.Tight.interior
#print axioms Strip.Ledger.middle_balance
#print axioms Strip.Ledger.end_balance
#print axioms Strip.Ledger.total
#print axioms Strip.Ledger.board
#print axioms Strip.Ledger.upper18
#print axioms Strip.Ledger.ceiling18
#print axioms Strip.Connected.crossing
#print axioms Strip.Connected.reachable
#print axioms Strip.Connected.rows
#print axioms Strip.Connected.cols
#print axioms Strip.Slide.move
#print axioms Strip.Slide.rotate
#print axioms Strip.Acyclic.even
#print axioms Strip.Acyclic.noRing
#print axioms Strip.Acyclic.noCycle
#print axioms Strip.Branches.simple
#print axioms Strip.Branches.separate
#print axioms Strip.Branches.branch
#print axioms Strip.Cells.filtered
#print axioms Strip.Cells.partition_length
#print axioms Strip.Label.forced
#print axioms Strip.Label.reverse
#print axioms Strip.Label.labels
#print axioms Strip.Label.partners
#print axioms Strip.Matching.balance
#print axioms Strip.Matching.full
#print axioms Strip.Matching.inner
#print axioms Strip.Matching.two
#print axioms Strip.Matching.census
#print axioms Strip.TreeCount.adjacent_iff
#print axioms Strip.TreeCount.orientation
#print axioms Strip.TreeCount.exchange
#print axioms Strip.TreeCount.twice
#print axioms Strip.Corners.rim_iff
#print axioms Strip.Corners.four
#print axioms Strip.Incidence.localCount
#print axioms Strip.Incidence.directions
#print axioms Strip.Incidence.contacts
#print axioms Strip.Incidence.layout
#print axioms Strip.Incidence.identity
#print axioms Strip.Incidence.boundary
#print axioms Strip.Incidence.sharpen
#print axioms Strip.Incidence.upper
#print axioms Strip.Combining.bounds18
#print axioms Strip.Combining.exact18
#print axioms Strip.Combining.tail18
#print axioms Strip.Combining.dvd18
#print axioms Strip.Uniqueness.rigid
#print axioms Strip.Uniqueness.unique
#print axioms Strip.Uniqueness.canonical
#print axioms Strip.Structural.charge_iff
#print axioms Strip.Structural.fromLedger
#print axioms Strip.Structural.strips
#print axioms Strip.Rays.alternative
#print axioms Strip.Rays.upper15
#print axioms Strip.Rays.upper18
#print axioms Strip.Rays.of15
#print axioms Strip.Rays.of18
#print axioms Strip.LoanBlock.balances
#print axioms Strip.LoanBlock.prepend
#print axioms Strip.LoanBlock.block
#print axioms Strip.LoanBlock.iterate
#print axioms Strip.Results.upper15
#print axioms Strip.Results.upper18
#print axioms Strip.Results.alternative15
#print axioms Strip.Results.alternative18
#print axioms Strip.Results.bounds18
#print axioms Strip.Results.exact18
#print axioms Strip.Results.tail18
#print axioms Strip.Chart.obtainData
#print axioms Strip.Chart.third
#print axioms Strip.Chart.notFrame
#print axioms Strip.Chart.inner
#print axioms Strip.Chart.unique
#print axioms Strip.Chart.pinConflict
#print axioms Strip.Chart.square
#print axioms Strip.Chart.parallel
#print axioms Strip.Chart.forced
#print axioms Strip.Chart.source
#print axioms Strip.Chart.spare
#print axioms Strip.Angles.mem_bends
#print axioms Strip.Angles.arms
#print axioms Strip.Angles.opposite
#print axioms Strip.Angles.fromArms
#print axioms Strip.Angles.pin
#print axioms Strip.Angles.separated
#print axioms Strip.Angles.spare
#print axioms Strip.Angles.isolated
#print axioms Strip.Angles.sum
#print axioms Strip.Angles.cost
#print axioms Strip.CombAccounts.account0
#print axioms Strip.CombAccounts.account1
#print axioms Strip.CombAccounts.account2
#print axioms Strip.CombAccounts.certificate0
#print axioms Strip.CombAccounts.certificate1
#print axioms Strip.CombAccounts.certificate2
#print axioms Strip.CombAccounts.tight0
#print axioms Strip.Spine.alternating
#print axioms Strip.Spine.even
#print axioms Strip.Band.nextFlip
#print axioms Strip.Band.nearFlip
#print axioms Strip.Band.row
#print axioms Strip.Band.col
#print axioms Strip.Band.splitTouch
#print axioms Strip.Band.diffRow
#print axioms Strip.Band.diffCol
#print axioms Strip.Band.existsCell
#print axioms Strip.Band.insideCell
#print axioms Strip.Band.beyond
#print axioms Strip.Band.pinNext
#print axioms Strip.Band.liftCentre
#print axioms Strip.Band.otherPin
#print axioms Strip.Shift.turn
#print axioms Strip.Shift.advance
#print axioms Strip.Shift.noRun
#print axioms Strip.Shift.noLink
#print axioms Strip.Allocation.own
#print axioms Strip.Rigidity.noFill
#print axioms Strip.Rigidity.beside
#print axioms Strip.Rigidity.horizontal
#print axioms Strip.Rigidity.propagate
#print axioms Strip.Rigidity.even
#print axioms Strip.Rigidity.sideTree
#print axioms Strip.Ends.loose
#print axioms Strip.Ends.allPins
#print axioms Strip.Ends.top
#print axioms Strip.Ends.bottom
#print axioms Strip.SideCount.repeated
#print axioms Strip.Total.covers
#print axioms Strip.Total.size
#print axioms Strip.Total.bound
#print axioms Strip.DryPay.beside
#print axioms Strip.DryPay.pays
#print axioms Strip.Segments.pays
#print axioms Strip.Settlement.middle
#print axioms Strip.Settlement.charge
#print axioms Strip.Settlement.upper
#print axioms Strip.Settlement.twoBounds
#print axioms Strip.Settlement.twoTail
#print axioms Strip.Settlement.gain
#print axioms Strip.Eighteen.ceiling
#print axioms Strip.Eighteen.exactMultiples
#print axioms Strip.Eighteen.twoError
#print axioms Strip.Eighteen.twoPeriodic
#print axioms Strip.Eighteen.gapError
#print axioms Strip.Eighteen.gapPeriodic
#print axioms Strip.Eighteen.recurrence
#print axioms Strip.Widths.subtract15
#print axioms Strip.Widths.subtract18
#print axioms Strip.Settlement.grouped
#print axioms Strip.Settlement.uniform
#print axioms Strip.Settlement.fifteen
#print axioms Strip.Offsets.twoBounds
#print axioms Strip.Offsets.threeBounds
#print axioms Strip.Offsets.diffBounds
#print axioms Strip.Offsets.decompose
#print axioms Strip.Offsets.exact_iff
#print axioms Strip.Offsets.multiples_iff
#print axioms Strip.Offsets.shift_iff
#print axioms Strip.Offsets.step_iff
#print axioms Strip.Offsets.six_iff
#print axioms Strip.Offsets.periodic
#print axioms Strip.Endpoint.criterion
#print axioms Strip.Endpoint.opposite
#print axioms Strip.Endpoint.jump
#print axioms Strip.Endpoint.sufficient
#print axioms Strip.Endpoint.offsets
#print axioms Strip.Shift.turnAt
#print axioms Strip.Shift.forwardBase
#print axioms Strip.SideCount.overlap
#print axioms Strip.Outward.block
#print axioms Strip.ReachSide.extend
#print axioms Strip.Single.repeated
#print axioms Strip.Transfers.atLeast
#print axioms Strip.Transfers.one
#print axioms Strip.Transfers.two
#print axioms Strip.Transfers.empty
#print axioms Strip.Transfers.rescue
#print axioms Strip.Transfers.crossed
#print axioms Strip.Transfers.flagFour
#print axioms Strip.Transfers.flagFive
#print axioms Strip.Transfers.pairAtLeast
#print axioms Strip.Transfers.sum
#print axioms Strip.Transfers.bound
#print axioms Strip.PairEnd.endPair
#print axioms Strip.Fees.bound
#print axioms Strip.Donors.five
#print axioms Strip.Donors.flag
#print axioms Strip.Tile.x_all
#print axioms Strip.Tile.u_all
#print axioms Strip.Tile.x_iff
#print axioms Strip.Tile.u_iff
#print axioms Strip.Tile.good
#print axioms Strip.Tile.horizontal
#print axioms Strip.Tile.vertical
#print axioms Strip.Tile.west
#print axioms Strip.Tile.east
#print axioms Strip.Tile.north
#print axioms Strip.Tile.south
#print axioms Strip.Tile.above
#print axioms Strip.Tile.below
#print axioms Strip.Tile.northParallel
#print axioms Strip.Tile.southParallel
#print axioms Strip.Window.cut
#print axioms Strip.Window.feature
#print axioms Strip.Window.line_of
#print axioms Strip.Window.stack_of
#print axioms Strip.Window.rimN_of
#print axioms Strip.Window.rimS_of
#print axioms Strip.Window.side_of
#print axioms Strip.Window.top_of
#print axioms Strip.Window.bot_of
#print axioms Strip.Window.runN_of
#print axioms Strip.Window.runS_of
#print axioms Strip.Window.backed_of
#print axioms Strip.Window.defect_of
#print axioms Strip.Window.fromBoard
#print axioms Strip.LowCost.low
#print axioms Strip.Sieve.offer
#print axioms Strip.Interior.paid
#print axioms Strip.Fifteen.grouped
#print axioms Strip.Fifteen.ceiling
#print axioms Strip.Fifteen.twoError
#print axioms Strip.Fifteen.twoPeriodic
#print axioms Strip.Fifteen.threeError
#print axioms Strip.Fifteen.threePeriodic
#print axioms Strip.Fifteen.gapError
#print axioms Strip.Fifteen.gapPeriodic
#print axioms Strip.Fifteen.rates
#print axioms Strip.Fifteen.diverges
#print axioms Strip.Fifteen.recurrence
#print axioms Strip.TailCut.layers
#print axioms Strip.TailCut.prefixBound
#print axioms Strip.TailCut.finishBound
#print axioms Strip.TailCut.two
#print axioms Strip.TailCut.repeatMap
#print axioms Strip.TailCut.noHit
#print axioms Strip.TailCut.three
#print axioms Strip.TailCut.exact
#print axioms Strip.TailCut.exceptional
#print axioms Strip.TailCut.profile
#print axioms Strip.TailCut.periods
#print axioms Strip.SideFence.exclude
#print axioms Strip.SideFence.clear
#print axioms Strip.SideFence.step
#print axioms Strip.DenseIndex.dense
#print axioms Strip.StateSize.splitCount
#print axioms Strip.StateSize.rowCount
#print axioms Strip.StateSize.rows
#print axioms Strip.CodeBook.product
#print axioms Strip.CodeBook.pairs
#print axioms Strip.CodeBook.indexed
#print axioms Strip.Exchange.join
#print axioms Strip.Exchange.fits
#print axioms Strip.Exchange.mark
#print axioms Strip.Exchange.disjoint
#print axioms Strip.Exchange.hybrid
#print axioms Strip.SmallKey.keys
#print axioms Strip.DenseCut.extend
#print axioms Strip.DenseCut.split
#print axioms Strip.Peak.codeCount
#print axioms Strip.Peak.bounded
#print axioms Strip.Peak.density
#print axioms Strip.Peak.balance
#print axioms Strip.Peak.peak
#print axioms Strip.LocalPath.cross
#print axioms Strip.LocalPath.build
#print axioms Strip.LocalPath.Path.front
#print axioms Strip.LocalPath.Path.back
#print axioms Strip.LocalPath.Path.split
#print axioms Strip.LocalPath.sound
#print axioms Strip.LocalPath.exact_iff
#print axioms Strip.PathCap.follow
#print axioms Strip.PathCap.bound
#print axioms Strip.PathCap.two
#print axioms Strip.PathCap.three
#print axioms Strip.PathComplete.complete
#print axioms Strip.PathComplete.criterion
#print axioms Strip.PathComplete.two_iff
#print axioms Strip.PathComplete.three_iff
#print axioms Strip.FiniteTail.reduction
#print axioms Strip.FiniteTail.sharp
#print axioms Strip.FiniteTail.finite_iff
#print axioms Strip.FiniteTail.localTest
#print axioms Strip.FiniteTail.tables_iff
#print axioms Strip.FiniteTail.fromScans
#print axioms Strip.FiniteTail.exact
#print axioms Strip.FiniteTail.exceptional
#print axioms Strip.FiniteTail.profile
#print axioms Strip.FiniteTail.periods
#print axioms Strip.FiniteTail.viaTables
#print axioms Strip.DenseIndex.after
#print axioms Strip.Anchors.take
#print axioms Strip.Anchors.preserve
#print axioms Strip.Anchors.plus
#print axioms Strip.Anchors.changeMass
#print axioms Strip.Anchors.changeLen
#print axioms Strip.Anchors.best
#print axioms Strip.Anchors.choose
#print axioms Strip.Anchors.rangeCut
#print axioms Strip.Anchors.equal
#print axioms Strip.Anchors.tags
#print axioms Strip.ShortReturn.increase
#print axioms Strip.ShortReturn.recovery
#print axioms Strip.ShortReturn.rich
#print axioms Strip.ShortReturn.findPair
#print axioms Strip.Neutral.first
#print axioms Strip.Neutral.Loop.small
#print axioms Strip.Neutral.insert
#print axioms Strip.Neutral.pump
#print axioms Strip.Neutral.smaller
#print axioms Strip.Neutral.reach
#print axioms Strip.Neutral.seed
#print axioms Strip.Residues.early
#print axioms Strip.Residues.large
#print axioms Strip.Residues.monotone
#print axioms Strip.Residues.realise
#print axioms Strip.Residues.attain
#print axioms Strip.Residues.sample
#print axioms Strip.Residues.clock_pos
#print axioms Strip.Residues.divides
#print axioms Strip.Residues.period_pos
#print axioms Strip.Residues.period_six
#print axioms Strip.Residues.period_even
#print axioms Strip.Residues.move
#print axioms Strip.Residues.same
#print axioms Strip.Residues.arithmetic
#print axioms Strip.Residues.result
#print axioms Strip.Residues.error_same
#print axioms Strip.Residues.periodic
#print axioms Strip.GapTest.fold
#print axioms Strip.GapTest.criterion
#print axioms Strip.GapTest.iff_periods
#print axioms Strip.DenseCut.splitAfter
#print axioms Strip.BoardCheck.every_iff
#print axioms Strip.BoardCheck.someFull_iff
#print axioms Strip.BoardCheck.possible_iff
#print axioms Strip.BoardCheck.finish_iff
#print axioms Strip.BoardCheck.edits_iff
#print axioms Strip.BoardCheck.singles_iff
#print axioms Strip.BoardCheck.palettes_iff
#print axioms Strip.BoardCheck.budget_iff
#print axioms Strip.BoardCheck.minimal_iff
#print axioms Strip.BoardCheck.boards_iff
#print axioms Strip.BoardCheck.empty_iff
#print axioms Strip.BoardCheck.controls
#print axioms Strip.CornerCost.corner
#print axioms Strip.FeeWords.reject000020000
#print axioms Strip.FeeWords.reject0000110000
#print axioms Strip.FeeWords.reject000010100
#print axioms Strip.FeeWords.reject00010010
#print axioms Strip.FeeWords.reject0001011000
#print axioms Strip.FeeWords.reject0001001100
#print axioms Strip.FeeWords.reject0010101000
#print axioms Strip.FeeWords.reject000100200
#print axioms Strip.RowLedger.seen
#print axioms Strip.RowLedger.bit
#print axioms Strip.RowLedger.present
#print axioms Strip.RowLedger.outside
#print axioms Strip.RowLedger.four
#print axioms Strip.RowLedger.fee_le
#print axioms Strip.RowLedger.supported
#print axioms Strip.RowLedger.unsupported
#print axioms Strip.RowLedger.sum_eq
#print axioms Strip.RowLedger.identity
#print axioms Strip.RowLedger.heavy18
#print axioms Strip.RowLedger.heavy15
#print axioms Strip.RowLedger.clean
#print axioms Strip.RowLedger.small
#print axioms Strip.RowLedger.unit
#print axioms Strip.RowLedger.size
#print axioms Strip.RowLedger.treeNeed
#print axioms Strip.RowLedger.angleOfEdge
#print axioms Strip.RowLedger.separate
#print axioms Strip.UnitRow.not_one18
#print axioms Strip.UnitRow.not_one15
#print axioms Strip.WordBound.ok8
#print axioms Strip.WordBound.ok17
#print axioms Strip.WordBound.run
#print axioms Strip.CornerGrid.localRules
#print axioms Strip.CornerGrid.credit
#print axioms Strip.CornerGrid.lower
#print axioms Strip.CornerSharp.tight
#print axioms Strip.CornerSum.cols
#print axioms Strip.CornerSum.pair
#print axioms Strip.CornerSum.endBound
#print axioms Strip.CornerSum.splitRows
#print axioms Strip.CornerSum.reserve
#print axioms Strip.CornerSum.cap
#print axioms Strip.CornerSum.upper
#print axioms Strip.RowWindow.atCol
#print axioms Strip.RowWindow.bits
#print axioms Strip.RowWindow.edge
#print axioms Strip.RowWindow.full
#print axioms Strip.RowWindow.need
#print axioms Strip.RowWindow.maxFull
#print axioms Strip.RowWindow.maxOuter
#print axioms Strip.RowWindow.spaced
#print axioms Strip.RowWindow.side
#print axioms Strip.RowWindow.window
#print axioms Strip.RowWindow.site
#print axioms Strip.RowWindow.charge_eq
#print axioms Strip.RowWindow.noOne18
#print axioms Strip.RowWindow.noOne15
#print axioms Strip.RowWindow.violation18
#print axioms Strip.RowWindow.violation15
#print axioms Strip.StandardRun.triple
#print axioms Strip.StandardRun.propagate
#print axioms Strip.StandardRun.five15
#print axioms Strip.StandardRun.five18
#print axioms Strip.StandardRun.six18
#print axioms Strip.StandardRun.subFive
#print axioms Strip.StandardRun.run18
#print axioms Strip.StandardRun.run15
#print axioms Strip.StandardRun.fiveOrFees18
#print axioms Strip.BandBudget.head
#print axioms Strip.BandBudget.split
#print axioms Strip.BandBudget.first
#print axioms Strip.BandBudget.count
#print axioms Strip.BandBudget.lengthBound
#print axioms Strip.BandBudget.run
#print axioms Strip.BandBudget.run8
#print axioms Strip.BandBudget.run17
#print axioms Strip.BandBudget.actual
#print axioms Strip.BandBudget.actual8
#print axioms Strip.BandBudget.actual17
#print axioms Strip.BandBudget.violation
#print axioms Strip.ColourRun.missing
#print axioms Strip.ColourRun.obtainColours
#print axioms Strip.ColourRun.band18
#print axioms Strip.ColourRun.band15
#print axioms Strip.ColourRun.placed
#print axioms Strip.ColourRun.avoid
#print axioms Strip.ColourRun.tree
#print axioms Strip.ColourRun.pin
#print axioms Strip.ColourRun.insideRow
#print axioms Strip.ColourRun.flanks
#print axioms Strip.ColourRun.four
#print axioms Strip.ColourRun.off
#print axioms Strip.ColourRun.alternating
#print axioms Strip.ColourRun.joint
#print axioms Strip.ColourRun.phase
#print axioms Strip.ColourRun.along
#print axioms Strip.ColourRun.across
#print axioms Strip.ColourRun.freeze
#print axioms Strip.ColourRun.leftFrame
#print axioms Strip.ColourRun.rightFrame
#print axioms Strip.ColourRun.sides
#print axioms Strip.ColourRun.terminal
#print axioms Strip.ColourRun.word
#print axioms Strip.ColourRun.extract18
#print axioms Strip.ColourRun.extract15
#print axioms Strip.CornerEnd.payFour
#print axioms Strip.CornerEnd.noBend
#print axioms Strip.CornerEnd.boundary
#print axioms Strip.EndBudget.add
#print axioms Strip.EndBudget.choose
#print axioms Strip.EndBudget.trim
#print axioms Strip.FeeGrid.safe
#print axioms Strip.Turn.position
#print axioms Strip.TurnRow.putL
#print axioms Strip.TurnRow.putC
#print axioms Strip.TurnRow.putR
#print axioms Strip.TurnRow.cols
#print axioms Strip.TurnRow.partialEdge
#print axioms Strip.BandRelease.release
#print axioms Strip.BandRelease.spare
#print axioms Strip.BandRelease.one
#print axioms Strip.BandRelease.minimal
#print axioms Strip.BandRelease.restore
#print axioms Strip.BandRelease.clearBand
#print axioms Strip.BandRelease.neighbours
#print axioms Strip.BandRelease.oldOutside
#print axioms Strip.CleanBand.interval
#print axioms Strip.CleanBand.extract
#print axioms Strip.CleanBand.eight
#print axioms Strip.CleanBand.seventeen
#print axioms Strip.AnchorCheck.inventory
#print axioms Strip.AnchorCheck.height
#print axioms Strip.AnchorCheck.bracket
#print axioms Strip.AnchorCheck.check_iff
#print axioms Strip.AnchorCheck.exact_iff
#print axioms Strip.AnchorCheck.tests_iff
#print axioms Strip.AnchorCheck.all38
#print axioms Strip.AnchorCheck.fewer
#print axioms Strip.AnchorMove.ready
#print axioms Strip.AnchorMove.available
#print axioms Strip.AnchorMove.transport
#print axioms Strip.AnchorMove.propagate
#print axioms Strip.AnchorMove.two_iff
#print axioms Strip.AnchorMove.finite
#print axioms Strip.AnchorMove.route38
#print axioms Strip.AnchorMove.route28
#print axioms Strip.AnchorMove.periods
#print axioms Strip.BandInsert.rowEq
#print axioms Strip.BandInsert.grow
#print axioms Strip.BandInsert.armL
#print axioms Strip.BandInsert.armR
#print axioms Strip.BandInsert.classify
#print axioms Strip.BandInsert.original
#print axioms Strip.BandInsert.inBand
#print axioms Strip.BandInsert.centre
#print axioms Strip.BandInsert.marked
#print axioms Strip.BandInsert.aboveBelow
#print axioms Strip.BandInsert.room
#print axioms Strip.BandInsert.missing
#print axioms Strip.BandInsert.releaseArm
#print axioms Strip.BandInsert.internal
#print axioms Strip.BandInsert.minimal
#print axioms Strip.BandInsert.external
#print axioms Strip.BandInsert.combine
#print axioms Strip.TurnEdit.transfer
#print axioms Strip.TurnEdit.context
#print axioms Strip.TurnEdit.locate
#print axioms Strip.TurnEdit.palette
#print axioms Strip.TurnEdit.sizes
#print axioms Strip.TurnEdit.insert
#print axioms Strip.TurnEdit.grow
#print axioms Strip.Plateau.range
#print axioms Strip.Plateau.step
#print axioms Strip.Plateau.monotone
#print axioms Strip.Plateau.properties
#print axioms Strip.Plateau.maximum
#print axioms Strip.Plateau.constant
#print axioms Strip.Plateau.tail
#print axioms Strip.Plateau.zero
#print axioms Strip.Plateau.down
#print axioms Strip.Plateau.through127
#print axioms Strip.Plateau.local_iff
#print axioms Strip.Plateau.global_iff
#print axioms Strip.Plateau.original
#print axioms Strip.Plateau.reduction
#print axioms Strip.Plateau.periods
#print axioms Strip.Plateau.contract
#print axioms Strip.WordBound.lengthBound
#print axioms Strip.LastFailure.noRun
#print axioms Strip.LastFailure.narrow
#print axioms Strip.LastFailure.inventory
#print axioms Strip.LastFailure.short
#print axioms Strip.LastFailure.iff28
#print axioms Strip.LastFailure.iff38
