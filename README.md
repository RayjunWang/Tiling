# Continuous rectangular tilings of free binary shifts

This Lean project proves Theorem 1 of *Continuous rectangle
tilings of the free shift in dimensions one through four*. The theorem
characterizes when a nonempty finite palette of fixed-orientation boxes in
ℤᵈ permits a continuous equivariant tiling of the free binary shift. The
criterion combines a volume gcd of one with a simultaneous prime
nondivisibility condition on every pair of distinct axes.

The main declaration is `ContinuousRectangleTilings.classification`. Its
kernel axiom report lists `propext`, `Classical.choice`, and `Quot.sound`.
[Classification theorem](Theorems/Thm_ContinuousRectangleTilings_classification.lean)

## Proof status

- The [mixed cap with machine placement](Theorems/RectangleTilingsMixedCapActualMachine.lean)
  constructs its chart and fits the actual endpoint cells while preserving the inward outlets.
- The [constructed waiting stage](Theorems/RectangleTilingsConstructedWaitingStage.lean)
  builds the owner chart from literal physical boxes and keeps the same array boundary on both sides.

- The [native event guard construction](Theorems/RectangleTilingsActualJointNativeEventGuards.lean)
  starts from literal band footprints and their exact start and end tags.
  The [event stage](Theorems/RectangleTilingsProtectedLiteralEventStage.lean)
  uses positive chart fills and chooses all of its outlets jointly.
- The [mixed waiting stage](Theorems/RectangleTilingsMixedStationaryWaiting.lean)
  keeps the same array carriers and the original parked lanes while filling a periodic slab.

- The [scheduled run cap readback](Theorems/RectangleTilingsCapRunReadback.lean)
  identifies the exact attached cap footprint of each complete run wrapper.
  The [run collar construction](Theorems/RectangleTilingsRunCapCollarFamily.lean)
  fills the outside collars through arbitrary fat cap heights and keeps the original wrappers.
- The [wrapped bottom chart](Theorems/RectangleTilingsWrappedBottomChart.lean) and
  [compressed cap cover](Theorems/RectangleTilingsChartAuxiliaryCover.lean) support long
  stationary exclusions and bounded marked holes.
- The [fixed receiver recoding](Theorems/RectangleTilingsFixedReceiverRecoding.lean)
  preserves the old cap interface and sends its finite inventory into a larger receiver.

- The [protected fixed-end array machine](Theorems/RectangleTilingsProtectedFixedOutsideArrayMachine.lean)
  preserves the original endpoints and compiles all actual active rows together.
  The [protected inward cap](Theorems/RectangleTilingsUniformProtectedFinalCap.lean)
  chooses its arrays inside the prescribed machine cell and preserves their anchors.
- The [two-ended collector](Theorems/RectangleTilingsCollectorResidualAssembly.lean)
  reads the stationary lanes and actual terminal clips in each chronological cell.
  The [bridge charge calculation](Theorems/RectangleTilingsCollectorBridgeNeutrality.lean)
  proves neutrality of the terminal clips once the outside movie is filled.
- The [whole phase wrapper](Theorems/RectangleTilingsWholeWrapperCollectorGeometry.lean)
  keeps original physical footprints intact across both caps. Its normal phase
  uses the original period even when the private connecting rooms use a larger mesh.

- The global [four-dimensional tiling construction](Theorems/RectangleTilingsUniformDirectionalGlobal.lean)
  consumes the local directional filler and derives the equivariant carrier placement
  and exact owner residuals from the two arithmetic hypotheses.
- The [literal chronology](Theorems/RectangleTilingsActualDirectionalMovieChronology.lean)
  preserves every event band and the reserved collector interval. The
  [fixed-end array machine](Theorems/RectangleTilingsFixedOutsideArrayMachine.lean)
  implements the positive three-stage movie and both joins at the actual
  event and cap anchors.
- [Protected outlets](Theorems/RectangleTilingsSeparatedPrimitiveExports.lean)
  preserve whole normal intervals, including one-period runs. [Recoding pairs](Theorems/RectangleTilingsRecodingFaceFamily.lean)
  preserve those intervals and cancel in the full charge ring.
  [Collector closure](Theorems/RectangleTilingsLiteralCollectorClosure.lean)
  transfers the global zero charge to the literal collector prefixes.
- [Positive native branches](Theorems/RectangleTilingsNativeBranchBulk.lean)
  carry each bounded event input through its own late receiving chamber.
  The [cap finger enclosure](Theorems/RectangleTilingsPhaseCapFingers.lean)
  retains physical footprints across a processor cap.

- [Whole-class selection](Theorems/RectangleTilingsActualWholeClassSelection.lean)
  builds coherent run data from actual coarse charts, and
  [active request completeness](Theorems/RectangleTilingsChosenActiveRequestCompleteness.lean)
  recovers every selected edge at its negative owner. [Compact packet reduction](Theorems/RectangleTilingsCompactPacketReduction.lean)
  preserves all owner charges, while [relocation](Theorems/RectangleTilingsCompactRelocation.lean)
  records the exact correction intervals.
- [Sparse inventory traces](Theorems/RectangleTilingsSparseInventoryTraces.lean)
  and the [prescribed-layout bridge](Theorems/RectangleTilingsPrescribedSparseChargeBridge.lean)
  realize complete positive relation movies. [Multi-carrier movies](Theorems/RectangleTilingsMultiDenseContactGeometry.lean)
  retain the whole arrays that are waiting.
- The [clipped interior-event stage](Theorems/RectangleTilingsSideContactStage.lean)
  and [corner terminal cap](Theorems/RectangleTilingsCornerTerminalStage.lean)
  handle literal side and corner contacts. [Terminal closure](Theorems/RectangleTilingsGatheredPortClosure.lean)
  joins a prepared lower schedule to a gathered cap at its fixed height.
- The [bounded physical hole filler](Theorems/RectangleTilingsBoundedPhysicalHoleFiller.lean)
  tiles a zero-charge three-dimensional box with bounded rectangular holes.
  It preserves literal hole coordinates, including boundary contacts, and
  fills the periodic collars of the enlarged macro holes. The
  [routed fragment filler](Theorems/RectangleTilingsRoutedFragmentFiller.lean)
  uses the macro-hole construction to tile a connected fat complex around its
  literal face packets.
- [Periodic physical columns](Theorems/RectangleTilingsPeriodicPhysicalColumns.lean)
  lift a bounded punctured slice into a stationary four-dimensional slab.
  [Physical array closure](Theorems/RectangleTilingsPhysicalArrayClosure.lean)
  derives the required array relations from exact four-dimensional charge,
  including the literal cap and the non-movie channels.
- [Scheduled run reserves](Theorems/RectangleTilingsRunAllocation.lean)
  keep the original normal intervals and cap contacts, prove disjointness
  across the event schedule, and restore all wrappers after the array joins.
  [Reserve neutrality](Theorems/RectangleTilingsRunReserveNeutrality.lean)
  gives the exact projected and array charges.
- [The phase processor](Theorems/RectangleTilingsEndpointGridPhaseProcessor.lean)
  derives the positive filling from the literal separated-rod endpoint grid.
  [Carrier padding](Theorems/RectangleTilingsStraightCarrierAlignment.lean)
  positively aligns straight foreign carriers, including a different phase
  of the same normal direction.
- [Local event outlets](Theorems/RectangleTilingsLocalCohortOutlet.lean)
  have uniformly bounded packets. The [receiver](Theorems/RectangleTilingsSeparatedReceiverRelay.lean)
  accepts them at the original gap and can place its outputs at a
  prescribed larger gap.
- [Annular shells](Theorems/RectangleTilingsNetworkAnnularShell.lean)
  retain connectivity around terminal arms, and
  [protected straight links](Theorems/RectangleTilingsNetworkCorridorShell.lean)
  connect two actual rooms through matched windows.
- [Volume](Theorems/RectangleTilingsVolume.lean) proves that existence of a
  tiling forces the volumes to have gcd one. Its proof builds the binary
  configuration with compact free orbit closure, transfers a local rule to
  finite tori, and counts the tiles.
- [Planar bar obstruction](Theorems/RectangleTilingsPlanarObstruction.lean)
  rules out a continuous tiling by orthogonal bars of prime lengths.
  The proof extracts a [strongly irreducible periodic subsystem](Theorems/RectangleTilingsPeriodicSubsystem.lean),
  glues consecutive-period rows, and uses the [free-product common-root theorem](Theorems/RectangleTilingsCommonRoots.lean)
  on their cocycle values.
- [Necessity](Theorems/RectangleTilingsNecessity.lean) proves that both
  arithmetic conditions follow from a continuous tiling. It reduces the
  remaining direction in dimensions one through four to sufficiency in
  dimension four.
- [Dimensions one and two](Theorems/RectangleTilingsLowDimensions.lean)
  have the full classification. The proof fills large boxes by
  [one-axis bands](Theorems/RectangleTilingsAxisBands.lean) and
  [two-axis strips](Theorems/RectangleTilingsTwoAxisBands.lean).
- [Region charges](Theorems/RectangleTilingsRegionCharge.lean) and the
  [annihilators](Theorems/RectangleTilingsAnnihilator.lean) establish the
  algebraic charge identities used in the positive construction. The
  [coarse partition](Theorems/RectangleTilingsCoarsePartition.lean) is
  continuous and equivariant, with bounded widths and separated distinct
  nearby face levels. [Merged macrogrid carriers](Theorems/RectangleTilingsMacroFatness.lean)
  have a uniform lower bound on the widths of their nonempty intersections with
  coarse boxes. Their [signed charge identity](Theorems/RectangleTilingsFatCurrent.lean)
  preserves the charge of every finite region across all grid phases.
  [Geometric run compression](Theorems/RectangleTilingsRunGeometry.lean)
  gives a disjoint box subdivision and a charge expansion into a bounded
  core and literal axis runs. [Joint anchor classes](Theorems/RectangleTilingsJointAnchorClasses.lean)
  give aligned families from the actual marked and incidence data, preserve
  the original finite-region charge, and bound the catalogue of each coarse
  owner. [Actual carrier routing](Theorems/RectangleTilingsActualCarrierRouting.lean)
  balances the full vector on shared coarse faces.
- [Positive phase annuli](Theorems/RectangleTilingsPositiveAnnulus.lean)
  provide exact fragment-charge inverses, including the construction that
  preserves a tangent interval. The [fat full-cut](Theorems/RectangleTilingsFatAnnulus.lean)
  and [fat fixed-tangent](Theorems/RectangleTilingsFatTangentAnnulus.lean)
  inverses have uniformly bounded carrier count and collar width.
- [Relocation](Theorems/RectangleTilingsRelocation.lean) tracks the two literal
  correction runs at each coarse box. [Face routing](Theorems/RectangleTilingsIncidenceRouting.lean)
  expresses balanced orthant charges via signed weights along adjacent faces.
  [Face generators](Theorems/RectangleTilingsFaceChargeGenerators.lean) give a
  finite catalogue of literal three-dimensional face fragments for these
  weights. [Positive face packets](Theorems/RectangleTilingsPositiveFaceCharges.lean)
  realize their signs by translates and separate the carriers. [Run packets](Theorems/RectangleTilingsRunFacePackets.lean)
  lift them through prescribed period-divisible intervals.
  [Common-interval routing](Theorems/RectangleTilingsSliceFaceRouting.lean)
  preserves the actual interval and uses transverse faces throughout.
  [Coherent compression](Theorems/RectangleTilingsCoherentRunCompression.lean)
  proves that the discarded pieces have zero charge separately in every
  owner. The [finite routing catalogue](Theorems/RectangleTilingsFiniteGraphRoutingCatalogue.lean)
  bounds the positive run requests before choosing lane positions.
  [Global run placement](Theorems/RectangleTilingsGlobalRunPlacement.lean)
  places colored requests on different faces with exact ownership and
  disjointness. [Actual request codes](Theorems/RectangleTilingsActualRunRequests.lean)
  bound the load of the phase-indexed requests and identify their actual
  labels from relative data. [Request transport](Theorems/RectangleTilingsRunRequestTransport.lean)
  derives their continuous equivariant coloring from the actual charts.
  [Relative packet batches](Theorems/RectangleTilingsRelativeRunBatches.lean)
  reconstruct bounded positive batches and verify the exact global union
  for supplied balanced relative inputs.
- [Large boxes](Theorems/RectangleTilingsLargeBoxes.lean) proves that a
  sufficiently large unpunctured box tiles if and only if its charge
  vanishes. [Punctured backgrounds](Theorems/RectangleTilingsPuncturedBackground.lean)
  proves positive periodic-height tiling for planar bases with separated
  rectangular holes. [Sparse motion stages](Theorems/RectangleTilingsSparseMotionStage.lean)
  make fixed-type moves within these backgrounds.
  [Dense motion](Theorems/RectangleTilingsDenseMotionStage.lean) extracts
  and inserts extreme particles. [Sparse detours](Theorems/RectangleTilingsSparseDetourStages.lean)
  glue five positive stages through exact residue-matched joins.
- [Particle presentation](Theorems/RectangleTilingsParticlePresentation.lean)
  connects equal three-dimensional charges by positive inventory
  replacements, with [uniform trace bounds](Theorems/RectangleTilingsParticleTraceBounds.lean)
  and an [exact charge interpretation for placed columns](Theorems/RectangleTilingsPlacedParticleCharge.lean).
  [Tile replacement stages](Theorems/RectangleTilingsTileReplacementStages.lean)
  tile both literal directions through upward steps. The
  [typed transport chain](Theorems/RectangleTilingsParticleTransportStages.lean)
  fills all stages of the sparse transport plan. [Dense transport](Theorems/RectangleTilingsDenseTransportLeg.lean)
  joins an extraction to its detour, with a separate positive insertion
  in the reverse direction. [Dense context movies](Theorems/RectangleTilingsDenseContextMovies.lean)
  gather or disperse entire packets while keeping a prescribed sparse
  context. [Realized replacements](Theorems/RectangleTilingsRealizedParticleReplacement.lean)
  combine these movies with each positive relation and its exact inventory
  readback. [Sparse context transport](Theorems/RectangleTilingsSparseContextTransport.lean)
  transports a specified active part of a boundary while keeping its
  context. [Corner escape](Theorems/RectangleTilingsCornerEscape.lean) checks
  extraction and reverse insertion at a lower tangential boundary,
  including the lower-left corner.
- The [bottom emission](Theorems/RectangleTilingsBottomEmission.lean),
  [side-port cluster](Theorems/RectangleTilingsVariableSidePortEmission.lean),
  and [terminal cap](Theorems/RectangleTilingsTerminalBoundaryStage.lean)
  produce literal positive stages and verify the charges of their
  boundary inventories. [Stage composition](Theorems/RectangleTilingsProtectedStageComposition.lean)
  joins a prepared lower schedule to the terminal cap.
- [Array inventories](Theorems/RectangleTilingsArrayInventory.lean) relate
  exact four-dimensional charge equality to positive height updates and
  neutral births and deaths. [Array phases](Theorems/RectangleTilingsArrayPhaseCharges.lean)
  verify the resulting single-height paths for physical arrays on
  period-compatible cuts. [Prefix output arrays](Theorems/RectangleTilingsPrefixOutputArrays.lean)
  select bounded positive representatives in a given output room with
  exact charge and clearance. [Upper-band primitives](Theorems/RectangleTilingsAuxiliaryBaseCompiler.lean)
  construct the auxiliary palette and replace each suitable primitive with
  an original tiling up to a literal exported port. [Physical cohort outputs](Theorems/RectangleTilingsPhysicalCohortOutputs.lean)
  get the array charge directly from the physical holes at an interior
  endpoint. [Array height stages](Theorems/RectangleTilingsArrayHeightStages.lean)
  carry out original upward updates with the surrounding periodic fill.
- [Coalesced backgrounds](Theorems/RectangleTilingsCoalescedBackground.lean)
  produce a bounded rectangular partition around literal holes.
  [Auxiliary periodic backgrounds](Theorems/RectangleTilingsAuxiliaryPeriodicBackground.lean)
  turn that partition into a bounded primitive cover.
  [Private corridors](Theorems/RectangleTilingsPrivateCorridorBoxes.lean)
  preserve actual wire supports with three prisms per wire and tile a
  whole sufficiently thick prefix.
- [Fat face frames](Theorems/RectangleTilingsFatFaceFrames.lean) place
  charged packets on actual shared faces with disjoint windows.
  [Fat complex routing](Theorems/RectangleTilingsRoutedFatComplex.lean)
  gives simultaneous positive interfaces with exact side charges.
  [Assembly](Theorems/RectangleTilingsAssembly.lean)
  combines coherent crossing tiles and positive residual fillings into a
  continuous equivariant tiling. The
  [four-dimensional sufficiency proof](Theorems/RectangleTilingsActualAttachedWideCompletion.lean)
  supplies the directional filler, including the attached cap, for the
  classification.
- [Physical event bands](Theorems/RectangleTilingsPhysicalMovieEvents.lean)
  assign the literal endpoints and whole base runs to periodic bands. The
  [stationary slab](Theorems/RectangleTilingsDirectionalStationarySlab.lean)
  fills the physical gaps between those bands using the exact projected charge.
- [Positive cohort bands](Theorems/RectangleTilingsPositiveCohortBand.lean)
  compile the literal grouped endpoint inputs into an array inventory and
  protected side ports. [Local exterior charts](Theorems/RectangleTilingsAttachExteriorCharts.lean)
  attach independently cut physical neighborhoods to a connected coarse chart.
- [The collared cap](Theorems/RectangleTilingsConstructedCollaredCap.lean)
  supplies inward ports at a prescribed clearance from its stationary
  footprints and temporary reserves. [Chronological joins](Theorems/RectangleTilingsChronologicalArrayMovie.lean)
  connect phase-matched stages, and [cap restoration](Theorems/RectangleTilingsCapLookaheadFill.lean)
  tiles temporary reserves through the literal cap height.
- [Private terminal escapes](Theorems/RectangleTilingsRodTerminalEscapes.lean)
  construct separated processor neighborhoods around the real projected
  terminals and long rods. [Directional moduli](Theorems/RectangleTilingsDirectionalModuli.lean)
  give correction runs the minimum physical width while preserving the
  terminal filler's required divisibility.

## Build

The toolchain and Mathlib revision are pinned in the Lake project. With Elan
installed, run the following from the project directory.

~~~
lake exe cache get
lake build
~~~

## Sources

- *Continuous rectangle tilings of the free shift in dimensions one through
  four*, Theorem 1.
- Su Gao, Steve Jackson, Edward Krohne, and Brandon Seward, *Continuous
  combinatorics of abelian group actions*, Theorem 2.7.1.
  [arXiv:1803.03872](https://arxiv.org/abs/1803.03872)
- Nishant Chandgotia and Aditya Thorat, *Finitely dependent processes on
  subshifts*, Theorem 1.3.
  [arXiv:2605.02226](https://arxiv.org/abs/2605.02226)

The classification is also the goal of the
[Prove2Me mission proposal](https://prove2.me/my-missions/61255e88-e542-427a-986b-fdce7bd9c336).
