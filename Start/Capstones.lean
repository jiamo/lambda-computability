/-
# Capstones: the compiled register of terminal results

A *terminal* module of this library is one whose declarations are not used anywhere else: it is
the end of a chain of statements, not a step in one.  Being terminal is not a defect — a crowning
theorem has no consumers — but an *unregistered* terminal module is indistinguishable from a dead
end.  This module removes that ambiguity: every terminal module is represented here by one or more
`#check`s of the statement it exists to prove.

`#check` is the cheapest registration mechanism Lean offers: it verifies both the name and the
type, and it is checked by the compiler on every build, so the list cannot silently rot.

The mechanical gates that keep this honest live in `scripts/check_closure.py`:

1. **Import closure.**  Every `Start/*.lean` is reachable from `Start.lean` by imports (except a
   consumer of the whole library, such as `Start/Demo.lean`).
2. **Registration.**  Every module is either used by another module or registered here.
3. **Terminal statement first.**  A task is finished when the Lean type it promised appears in
   this file — not when a prose document says so.

Two modules of the library, `Start/TM2Partrec.lean` and `Start/TM2Forward.lean`, track a moving
`Mathlib` interface and are deliberately not registered here; they are used by
`Start/Kolmogorov.lean` and friends, so gate 2 covers them already.
-/

import Start.Boundary
import Start.CreativeIso
import Start.Inseparable
import Start.MyhillIso
import Start.CircuitShift
import Start.CobhamShift
import Start.CookLevinNPHard
import Start.SatToCircuitCob
import Start.ThreeSat
import Start.NPInter
import Start.PolyHierarchy
import Start.CookReckhow
import Start.AC0
import Start.CbvMachine
import Start.CbvStateWord
import Start.CbvStepFn
import Start.CbvAbsMachine
import Start.LazyStateWord
import Start.LazyStepFn
import Start.LazyAbsMachine
import Start.CbvCost
import Start.CwaBiInitial
import Start.CwaLcccOfPi
import Start.CwaStrictFunctor
import Start.CwaStrictSection
import Start.CwaStrictRigid
import Start.CwaStrictLax
import Start.CwaLaxCategory
import Start.CwaLaxWhisker
import Start.CwaLaxInterchange
import Start.CwaLaxBicat
import Start.PbCatBicat
import Start.CwaStrictLaxWhisker
import Start.CwaLaxBiInitial
import Start.CwaStrictFull
import Start.CwaTwoCellUniv
import Start.LambdaPiTypeUnique
import Start.AssemblyCcc
import Start.AssemblyLimits
import Start.AssemblyColimits
import Start.AssemblyNNO
import Start.AssemblyKleene
import Start.AssemblyKleeneBool
import Start.AssemblyProjective
import Start.AsmExRegImage
import Start.AsmExRegRegular
import Start.AsmExRegNotExact
import Start.AsmExRegCoeq
import Start.AsmExRegProj
import Start.AsmExRegEffective
import Start.AsmExRegProjStructure
import Start.AssemblySubobject
import Start.AssemblyImage
import Start.AssemblyRegular
import Start.AssemblyGlobalSections
import Start.Modest
import Start.ModestEquiv
import Start.ModestCcc
import Start.ModestColimits
import Start.ModestImage
import Start.ModestNNO
import Start.ModestReflect
import Start.PERNNO
import Start.PERSystemF
import Start.PCAKleene
import Start.KleeneTwoBasic
import Start.KleeneTwo
import Start.PCAMorphism
import Start.Specker
import Start.SpeckerReal
import Start.ComputableReal
import Start.PCATotal
import Start.CwaPiType
import Start.CwaTypeModelSigma
import Start.CwaUnivMorLocal
import Start.DinfWadsworthSharp
import Start.DinfTagBelowSound
import Start.DinfEtaLimit
import Start.GraphNotFullyAbstract
import Start.InfiniteBohmTree
import Start.ScottKoymans
import Start.IntersectionNormalization
import Start.MultiTypes
import Start.KolmogorovPair
import Start.ChaitinIncompleteness
import Start.KolmogorovApprox
import Start.LambdaBetaEta
import Start.LambdaEtaPostpone
import Start.LambdaPiConsistent
import Start.LambdaPiEta
import Start.LambdaPiEtaPostpone
import Start.LambdaPiEtaConfluent
import Start.Rewriting
import Start.LambdaPiInfer
import Start.LambdaPiInitial
import Start.LambdaPiInitialUniv
import Start.LambdaPiInterpTransport
import Start.LambdaPiSelfIso
import Start.LambdaPiSelfMor
import Start.LambdaPiInitialModelHom
import Start.LevinKt
import Start.KolmogorovTime
import Start.LevinSearch
import Start.OracleCone
import Start.LimitLemma
import Start.PostTheoremTwo
import Start.ArithHierarchyProper
import Start.ArithBounded
import Start.ArithComplete
import Start.ArithIndexSets
import Start.OracleJoin
import Start.OracleUniversal
import Start.PostIncomplete
import Start.PostCreative
import Start.RiceCreative
import Start.CreativeCodeSets
import Start.RiceShapiro
import Start.EffectiveOperation
import Start.ScottCurry
import Start.SizeExplosion
import Start.UniformCAInst
import Start.UniformIterateInst
import Start.UniformSigFlat
import Start.UniformStateInst
import Start.UniformStateSubsume
import Start.UniformTMInst
import Start.CwaLaxNotUnique
import Start.LcccPseudofunctor
import Start.LcccBiequivalence
import Start.CwaDemocratic
import Start.CwaLcccOfFull
import Start.CwaStrictifyFull
import Start.CwaStrictifyEquiv
import Start.CwaFamiliesNoStrictify
import Start.KrivineBound
import Start.KrivineHeapCost
import Start.KrivineCobStep
import Start.KrivineCobBin
import Start.KrivineSpaceCalculus
import Start.KleeneNoRetraction
import Start.PCAOrder
import Start.SavitchReach
import Start.SpaceMachine
import Start.SpaceConfigCount
import Start.SavitchVM
import Start.SavitchSpace
import Start.SpaceCompile
import Start.SpaceProg
import Start.SpaceProgDemo
import Start.CobhamPspace
import Start.Qbf
import Start.QbfReach
import Start.SpacePadded
import Start.QbfCfgWord
import Start.QbfMachine
import Start.QbfClosed
import Start.QbfPspace
import Start.QbfVarBound
import Start.QbfWord
import Start.QbfWordStream
import Start.CobhamRange
import Start.CobhamFieldTake
import Start.CobhamStateEncoding
import Start.CobhamStateStep
import Start.CobhamStateBound
import Start.CobhamDecode
import Start.CobhamSubstring
import Start.CobhamCanonical
import Start.CobhamScan
import Start.CobhamClauseParse
import Start.CobhamDup
import Start.CobhamFilterStep
import Start.CobhamFilterIter
import Start.CobhamResolvent
import Start.CobhamFieldIter
import Start.CobhamFieldMem
import Start.CobhamEncClause
import Start.CobhamEncCnf
import Start.CobhamSeen
import Start.CobhamMemQuery
import Start.CobhamNthField
import Start.ResolutionProofSystem
import Start.ResolutionLength
import Start.ResolutionTreeCode
import Start.ResolutionTreeParse
import Start.QbfCobPrefix
import Start.CobhamFields
import Start.QbfCobEqBlock
import Start.QbfCobLevel
import Start.CobhamCond
import Start.CobhamUnary
import Start.CobhamFieldsApp
import Start.QbfMachineDepth
import Start.QbfCobCfg
import Start.QbfCobStepCase
import Start.QbfCobStep
import Start.QbfCobInitAcc
import Start.QbfCobLevels
import Start.QbfCobMachine
import Start.QbfCobReduction
import Start.QbfHard
import Start.QbfCodeSpace
import Start.QbfArith
import Start.KrivineSpaceConfig
import Start.KrivineSpaceND
import Start.OracleCob
import Start.OracleClasses
import Start.OracleSpace
import Start.OracleDiag
import Start.OracleEnum
import Start.BakerGillSolovay
import Start.Relativization
import Start.OracleNPSpace
import Start.OracleUse
import Start.Priority
import Start.QbfEvalCob
import Start.AbstractLob
import Start.Resolution
import Start.QbfLinearize
import Start.InteractiveProof
import Start.SumCheck
import Start.FieldCob
import Start.CobhamTimeIter
import Start.SumCheckReplay
import Start.CoinDecode
import Start.ShamirWords
import Start.ShamirSim
import Start.ShamirIP
import Start.IPSpace
import Start.HMSystemF
import Start.HMPrincipal
import Start.PTSNormalization
import Start.PTSLambdaPi
import Start.OracleDegreeBridge
import Start.LogspaceDeterministic
import Start.SolenoidalHalting
import Start.StarHeightMain
import Start.WLMain
import Start.DepthThreeMain
import Start.DepthThreeMachineCompilation
import Start.DepthThreeTapeScan
import Start.LogspaceAmplification
import Start.LogspaceEquality
import Start.RigidityBridge
import Start.RigidityArithmeticRepresentation
import Start.PTSSystemFElab
import Start.PTSHurkens
import Start.SpaceToLogspaceTransfer
import Start.LogspaceToSpaceStep
import Start.LogspaceTransferRandomized
import Start.LogspaceToSpaceTransition
import Start.LogspaceToSpaceInit
import Start.LogspaceToSpaceCompile
import Start.LogspaceTransferEquiv
import Start.KolmogorovCount
import Start.KolmogorovCountLower
import Start.PTSLambdaPiEmbed
import Start.PTSFOmegaKinds
import Start.CoCModel
import Start.CoCSN
import Start.SpaceRandomized
import Start.RandSpaceUpstreamProb
import Start.RandSpaceToUpstream
import Start.RandSpaceToUpstreamSim
import Start.RandSpaceToUpstreamSpace
import Start.SpaceRandomizedRuns
import Start.RandUpstreamToSpace
import Start.RandUpstreamToSpaceSeg
import Start.RandUpstreamToSpaceSim
import Start.RandUpstreamToSpaceClass
import Start.SpaceRandomizedLogspace
import Start.StarHeightSingleSplit
import Start.StarHeightCommutative
import Start.MacroTransducer
import Start.CobhamMacro
import Start.MultiTapeMacro
import Start.MultiTapeCobham
import Start.DepthThreeHost
import Start.PTSNormalize
import Start.CoCInfer
import Start.PTSExpansion
import Start.PTSExpansionLevels
import Start.PTSExpansionBeyondPoll
import Start.PTSExpansionPoll
import Start.PTSSyntaxDirected
import Start.PTSExpansionLocal
import Start.PTSSyntaxDirectedFunctional
import Start.PTSExpansionCube
import Start.KolmogorovIndexCode
import Start.ResolutionPHP
import Start.CwaId
import Start.SwitchingLemma
import Start.ParityNotAC0
import Start.StarHeightGroups
import Start.PTSExpansionLambdaP
import Start.StarHeightResetCount
import Start.StarHeightIndexThree
import Start.ResolutionDag
import Start.ResolutionDagCheck
import Start.StarHeightClosure
import Start.StarHeightTransfer
import Start.StarHeightPrimeCount
import Start.StarHeightPrimeIndex
import Start.StarHeightA4Core
import Start.ResolutionPHPWidth
import Start.ResolutionPHPDag
import Start.PTSExpansionLambdaPOmegaBar
import Start.PTSExpansionLambdaPOmegaBarSkel
import Start.StarHeightWreathStep
import Start.SpaceNProg
import Start.SpaceNProgConverse
import Start.SpaceNProgLoop
import Start.StarHeightLocalDFA
import Start.StarHeightCoreCode
import Start.StarHeightCoreIdentity
import Start.StarHeightCoreClassCheck
import Start.StarHeightCoreClasses
import Start.StarHeightCoreHeight
import Start.StarHeightIndexThreeAll
import Start.StarHeightBourne
import Start.GroupOrderLtTwenty
import Start.StarHeightOrderLtTwenty
import Start.StarHeightIndexFour
import Start.StarHeightZ4Core
import Start.StarHeightAperiodic
import Start.StarHeightZ4PM1
import Start.StarHeightStarFreeAperiodic
import Start.StarHeightRot2Obstruction
import Start.StarHeightZpWalk
import Start.StarHeightZpPairs
import Start.StarHeightZpCore
import Start.StarHeightZpCoreHeight
import Start.StarHeightIndexPrime
import Start.StarHeightIndexFourLetters
import Start.StarHeightElementary
import Start.StarHeightHCore
import Start.StarHeightS4
import Start.StarHeightPSTLanguage
import Start.StarHeightPST
import Start.StarHeightPSTObstruction
import Start.StarHeightPSTReturns
import Start.StarHeightDFAReturns
import Start.StarHeightPSTHeightOne
import Start.StarHeightPSTRecognizer
import Start.GroupOrderLtTwentyFour
import Start.StarHeightOrderLtTwentyFour
import Start.GroupOrderTwentyF20
import Start.StarHeightOrderLtTwentyFourF20
import Start.StarHeightCosetFamily
import Start.StarHeightRenaming
import Start.StarHeightS4Classes
import Start.StarHeightS4TwoLetters
import Start.StarHeightLift
import Start.StarHeightS4Coxeter
import Start.StarHeightS4ThreeBase
import Start.StarHeightS4ThreeHitsA
import Start.StarHeightS4ThreeHitsB
import Start.StarHeightS4ThreeTable
import Start.StarHeightS4ThreeCertsA
import Start.StarHeightS4ThreeCertsB
import Start.StarHeightS4ThreeCertsC
import Start.StarHeightS4ThreeCertsD
import Start.StarHeightS4ThreeCertsE
import Start.StarHeightS4ThreeLetters
import Start.StarHeightS4DoubleTransposition
import Start.StarHeightNilpotent
import Start.StarHeightUT4
import Start.StarHeightNilpotentFour
import Start.StarHeightNilpotentFourTwo
import Start.StarHeightShear
import Start.StarHeightZ4ModTwo
import Start.StarHeightColouredPairs
import Start.StarHeightCoreModTwo
import Start.StarHeightOrderEightCores
import Start.StarHeightLieBarrier
import Start.StarHeightAabbTwo
import Start.StarHeightGroupHeightOne
import Start.PTSExpansionLambdaPOmegaBarCanon
import Start.PTSExpansionLambdaPOmegaBarObj
import Start.PTSExpansionLambdaPOmegaBarCon
import Start.PTSExpansionLambdaPOmegaBarEP
import Start.LambdaMu
import Start.LambdaMuCPS
import Start.CwaGroupoidUIP
import Start.LazyCost
import Start.CBPV
import Start.LambdaMuSN
import Start.PTSExpansionLambdaP2
import Start.LambdaMuSubstLemmas
import Start.GrpdPi
import Start.TypeClassExample
import Start.PTSExpansionHSubstSN
import Start.LazyTime
import Start.LambdaMuStep
import Start.GrpdPiSub
import Start.TypeClassCoherence
import Start.SystemFCoerce
import Start.PTSExpansionMeasures
import Start.LambdaMuSstr
import Start.GrpdPiLam
import Start.SystemFCTyConTypes
import Start.SystemFCTyCon
import Start.TypeClassUnannotated
import Start.TypeClassSuper
import Start.FsubGhelli
import Start.LambdaMuExpand
import Start.LambdaMuFund
import Start.GrpdPiApp
import Start.PTSExpansionPollRepair
import Start.FsubRowing
import Start.TypeClassSuperCoh
import Start.StlcNbE
import Start.StlcNbEComplete
import Start.FsubPierce
import Start.Minsky
import Start.GrpdPiNatural
import Start.LambdaPiLFEquiv
import Start.PTSExpansionRouteII
import Start.SizeChange
import Start.PTSErasureP2
import Start.PTSRouteIIErased
import Start.MinskyMacros
import Start.LambdaPiLFEquivPER
import Start.GrpdSigma
import Start.TypeClassSuperNorm
import Start.SizeChangeCallGraph
import Start.PTSRouteIITwoLevel
import Start.MinskyPair
import Start.MinskyUniversal
import Start.LambdaPiLFFundamental
import Start.GrpdSigmaFun
import Start.TypeClassSuperNormalize
import Start.PTSErasureP2Kind
import Start.PTSRouteIIFundamental
import Start.MinskyProg
import Start.MinskyProgMacros
import Start.MinskyUnpair
import Start.MinskyCompile
import Start.MinskyUndecidable
import Start.LambdaPiLFSkelTEq
import Start.LambdaPiLFTEqTypeLevelCounter
import Start.GrpdSigmaPair
import Start.TypeClassSuperExample
import Start.PTSErasureCoCOmega
import Start.PTSRouteIICoC
import Start.PTSRouteIICoCFundamental
import Start.PTSExpansionCoC
import Start.FsubComputable
import Start.TLCA4BMFixpoint
import Start.PTSExpansionSNGeneric
import Start.PTSExpansionCoCMorphism
import Start.PTSRouteIIMorphismCand
import Start.PTSExpansionWdepChain
import Start.PTSRouteIIMorphismFundamental
import Start.TLCA4BetaEta
import Start.PTSExpansionTop
import Start.PTSExpansionTopSN
import Start.PTSExpansionTopKindFree
import Start.TLCA4Polynomial
import Start.TLCA4PolyClosure
import Start.PTSExpansionTopSkel
import Start.TLCA4StatmanProof
import Start.PTSExpansionTopClassifyV
import Start.TLCA4TUnfold
import Start.GrpdPairComp
import Start.PTSExpansionTopInterpV
import Start.PTSExpansionTopInterpVBeta
import Start.PTSRouteIITopFundamental
import Start.TLCA4PolyHead
import Start.GrpdUnpair
import Start.GrpdSigmaSub
import Start.TLCA4TComponents
import Start.TLCA4TGrammar
import Start.TLCA4TNotFixpoint
import Start.PTSExpansionCCOSkel
import Start.TypeClassSuperFieldExample
import Start.PTSExpansionCCOSkelFun
import Start.PTSExpansionCCOClF
import Start.PTSExpansionCCOCodes
import Start.PTSExpansionCCOClFLimit
import Start.TypeClassSuperFieldMeasure
import Start.TLCA4QUnfold
import Start.TLCA4QStages
import Start.TLCA4QComponents
import Start.TLCA4XChain
import Start.TLCA4YComponents
import Start.TLCA4YGrammar
import Start.TLCA4YIndex
import Start.TLCA4QNotFixpoint
import Start.TLCA4Candidates
import Start.TypeClassSuperFieldHead
import Start.TypeClassSuperFieldCoh
import Start.TLCA4PolyIdentity
import Start.TLCA4HeadArity
import Start.TLCA4HeadArgs
import Start.TLCA4FirstMono
import Start.TLCA4HeadM
import Start.TLCA4SecondMono
import Start.TLCA4ThirdMono
import Start.TLCA4PrefixBound
import Start.TLCA4Automaton
import Start.TLCA4Escape
import Start.TLCA4Hit5Stages
import Start.TLCA4Hit5Components
import Start.TLCA4HitClasses
import Start.TLCA4StageGen
import Start.TLCA4TailShape
import Start.TLCA4TailW
import Start.TLCA4TailRestrict
import Start.TLCA4TailExt
import Start.TLCA4Hit5W
import Start.TLCA4Hit5S
import Start.TLCA4Hit5TW
import Start.TLCA4Hit5Grammar
import Start.TLCA4Hit5Core
import Start.TLCA4Hit5Index
import Start.TLCA4Hit5QFree
import Start.TLCA4Hit5Sep
import Start.TLCA4Hit5Fields
import Start.TLCA4Hit5NotFixpoint
import Start.TLCA4StageIndex
import Start.TLCA4NfGrammar
import Start.TLCA4NfCores
import Start.TLCA4Hit6NotFixpoint
import Start.TLCA4Hit10NotFixpoint
import Start.TLCA4StageNf
import Start.TLCA4NfStageK
import Start.MartinLofJoin
import Start.OmegaURandom
import Start.ModalGL
import Start.ModalGLComplete
import Start.StarHeightK3Metabelian
import Start.StarHeightTwoS3
import Start.LambdaPiLFTEqIncomplete
import Start.LambdaPiTypingE
import Start.LambdaPiLFLevel
import Start.LambdaPiLFAlgE
import Start.LambdaPiLFComplete
import Start.LambdaPiLFSound
import Start.LambdaPiLFDecide
import Start.MLTTConsequences
import Start.MLTTAlgComplete
import Start.MLTTDecide
import Start.MLTTCheckDecide
import Start.MLTTPTS
import Start.MLTTPTSNormal
import Start.MLTTPTSCumulative
import Start.BridgeMinsky
import Start.BridgeStlc
import Start.BridgeCBPV
import Start.BridgeSystemFC
import Start.BridgeStarHeight
import Start.BridgeWL
import Start.BridgeGL
import Start.BridgeSkT
import Start.BridgeSizeChange
import Start.BridgeSolenoidal
import Start.BridgeMLTTLambda
import Start.BridgeLambdaPCA
import Start.BridgeCwAMLTT
import Start.RigidityFoundation
import Start.DepthThreeFoundation
import Start.CobRegProg
import Start.CobRegCost
import Start.CobMultiTape
import Start.CobMultiTapeSim
import Start.CobMultiTapeMain
import Start.OracleElimSpace
import Start.OracleElimGadget
import Start.BgsTqbf
import Start.TqbfOracleSpace
import Start.SingleFoldBridge
import Start.BridgeTwoWay

/-! ## Interfaces of the untyped calculus

`Start/Boundary.lean` packages the reduction, encoding and computability development into records
a consumer can use without reaching into the proofs.
-/

#check @ReductionBoundary.roundtrip
#check @EncodingBoundary.fromConcrete
#check @ComputabilityInternalizer.toLambdaComputable

/-! ## Cost of reduction: the size explosion, and a reasonable cost model

`Start/SizeExplosion.lean`: there is a family of terms whose β-normal forms grow exponentially in
the number of steps, so the naive unit-cost model of β-reduction is not reasonable.

`Start/Krivine.lean`, `Start/KrivineDecode.lean` and `Start/KrivineBound.lean` give the positive
half for weak head evaluation.  The Krivine machine keeps the result *shared*, as code together
with an environment, which is what the size explosion forces; its `beta` transitions are exactly
the weak head β-steps of the term it stands for (`Krivine.Trans.decode_wstep`,
`Krivine.Run.decode_reducesIn`), the administrative ones do not change that term
(`Krivine.Trans.decode_eq`), and their number is polynomially bounded
(`Krivine.run_length_le_init`).  So the machine simulates the calculus with polynomial overhead
and the calculus counts the machine's β transitions: `Krivine.eval_cost`.

`Start/KrivineHeap.lean` and `Start/KrivineHeapCost.lean` perform those transitions.  The machine
is implemented on a code table and a heap in which the environments are shared
(`Krivine.Impl.hstep`, correct by `Krivine.Impl.hstep_trans` and `Krivine.Impl.hstep_isNone_iff`);
states are written as words, faithfully (`Krivine.Impl.encState_inj`) and shortly
(`Krivine.Impl.encState_length_le`), and a whole evaluation costs a polynomial in the size of the
term and the number of β-steps, counted in passes over the encoding
(`Krivine.Impl.eval_impl_cost`).

`Start/KrivineCobWord.lean` and `Start/KrivineCobStep.lean` supply the term that performs such a
pass, in the machine model `Complexity.Cob` — Cobham's class of polynomial-time word functions,
the model in which the uniformity of the Cook–Levin reduction is stated here.  Every field of the
encoding is read, skipped or rebuilt by a Cobham term, dereferencing an address is one
(`Krivine.Impl.eval_dropCellsT`), and so is the walk down an environment
(`Krivine.Impl.eval_walkT`).  The transition itself is the single term `Krivine.Impl.stepT`: on
the encoding of a valid state it evaluates to the encoding of the successor state, the empty word
standing for a stuck machine (`Krivine.Impl.eval_stepT`), and its cost in the model — the size of
the Boolean circuits it compiles into — is polynomial in the length of its input
(`Krivine.Impl.stepT_compiles`).  Composed with the transition count, this is the invariance
statement on a machine model of the library: `Krivine.Impl.eval_impl_cob_cost`.

`Start/KrivineSpace.lean` and its satellites do the same for **space**.  The space of an
implementation state is the number of heap cells reachable from its roots, only those cells are
ever read, and the others can be removed (`Start/KrivineSpaceGc.lean`); a collected state is
written in binary with a logarithmic overhead (`Start/KrivineSpaceLog.lean`); and the machine
collected at every transition performs the same run while holding exactly its live data
(`Krivine.Impl.eval_impl_space`).  `Start/KrivineSpaceCalculus.lean` supplies the measure on the
calculus side that this is compared with: the space of a closure is the number of nodes of the
tree that writes it down, and the space of a state is the space of its environment plus that of
the closures on its stack (`Krivine.State.cells`).  The implementation never holds more cells
than the state of the calculus it represents has nodes — sharing can only save
(`Krivine.Impl.space_le_cells_decState`) — so the peak of a collected run is bounded by any
bound on that measure along the run (`Krivine.Impl.gpeak_le_of_cells_le`), and an evaluation
runs in that space, written down with the logarithmic factor
(`Krivine.Impl.eval_impl_space_calculus`).  `Start/KrivineCobBin.lean` closes the loop on the
machine side: a pass over the *binary* encoding, where the fields have fixed width and the
offsets depend only on the width and the length of the stack, is a term of Cobham's class
(`Krivine.Impl.popStackBinT`); it rewrites the encoding of a state with a nonempty stack into
the encoding of the state with its stack popped (`Krivine.Impl.eval_popStackBinT`), and it
compiles into Boolean circuits of size polynomial in the length of its input
(`Krivine.Impl.popStackBinT_compiles`).

`Start/KrivineSpaceConfig.lean` connects that space measure with the machine model of
`Start/SpaceMachine.lean`: the binary word of a collected state is put on the work tape of a
configuration (`Krivine.Impl.spaceConfig`), the memory measure of that configuration is the
length of the word (`Krivine.Impl.spaceConfig_space`), the word still determines the state
(`Krivine.Impl.gcState_eq_of_spaceConfig_eq`), and the tape holds at least one bit per live cell
(`Krivine.Impl.space_le_spaceConfig_space`) and at most `O(S · log S)` bits when the code table,
the stack and the live data fit in a budget `S` (`Krivine.Impl.spaceConfig_space_le_of_budget`),
along a whole collected run in terms of its peak
(`Krivine.Impl.spaceConfig_space_le_of_run_budget`).  This is the memory half of the bridge; a
machine of `Start/SpaceMachine.lean` that *performs* Krivine transitions on that word, which is
what a `Complexity.Space.DSPACE` membership would need, is not formalised.
-/

#check @Lambda.exists_size_explosion
#check @Lambda.exists_size_explosion_steps
#check @Krivine.Trans.deterministic
#check @Krivine.isFinal_iff
#check @Krivine.Trans.decode_eq
#check @Krivine.Trans.decode_wstep
#check @Krivine.Run.decode_reducesIn
#check @Krivine.IsFinal.isWhnf_decode
#check @Krivine.eval_sound
#check @Krivine.exists_final_of_whnIn
#check @Krivine.Trans.maxCode_le
#check @Krivine.Trans.depthBound_le
#check @Krivine.run_length_le
#check @Krivine.run_length_le_init
#check @Krivine.eval_cost
#check @Krivine.Impl.hstep_trans
#check @Krivine.Impl.hstep_isNone_iff
#check @Krivine.Impl.encState_inj
#check @Krivine.Impl.encState_length_le
#check @Krivine.Impl.hstepCost_le
#check @Krivine.Impl.exists_hrun_of_run
#check @Krivine.Impl.eval_impl_cost
#check @Krivine.Impl.eval_dropCellsT
#check @Krivine.Impl.eval_countCellsT
#check @Krivine.Impl.eval_walkT
#check @Krivine.Impl.eval_stepT
#check @Krivine.Impl.stepT_compiles
#check @Krivine.Impl.eval_stepT_hrun
#check @Krivine.Impl.eval_impl_cob_cost
#check @Krivine.State.cells
#check @Krivine.Impl.reach_length_le_cells
#check @Krivine.Impl.space_le_cells_decState
#check @Krivine.Impl.gpeak_le_of_cells_le
#check @Complexity.Cob.eval_takeNT
#check @Krivine.Impl.eval_popStackBinT
#check @Krivine.Impl.popStackBinT_compiles
#check @Krivine.Impl.eval_impl_space_calculus
#check @Krivine.Impl.spaceConfig
#check @Krivine.Impl.spaceConfig_space
#check @Krivine.Impl.gcState_eq_of_spaceConfig_eq
#check @Krivine.Impl.space_le_spaceConfig_space
#check @Krivine.Impl.spaceConfig_space_le_of_budget
#check @Krivine.Impl.spaceConfig_space_le_of_run_budget


/-! `Start/KrivineSpaceND.lean` (`M14-KRIVINE-SPACE-CLASS`, partial): the collected Krivine
machine keeps the stack pointers pairwise distinct (`Krivine.Impl.StackND`, preserved by `hstep`
and by collection `gcState`), so along a collected run the stack has at most `gpeak` entries
(`Krivine.Impl.stack_length_le_gpeak`), and every state is written in at most
`(4 + 4·peak)·(width + 1)` bits without a separate stack-length hypothesis
(`Krivine.Impl.spaceConfig_space_le_gpeak_nd`, `.spaceConfig_space_le_gpeak_init`).  The tape
program performing the transitions on the binary encoding is still open. -/

#check @Krivine.Impl.StackND
#check @Krivine.Impl.gstep_stackND
#check @Krivine.Impl.stack_length_le_gpeak
#check @Krivine.Impl.spaceConfig_space_le_gpeak_nd
#check @Krivine.Impl.spaceConfig_space_le_gpeak_init

/-! ## Recursion theory: Post's problem for many-one reducibility

`Start/PostSimple.lean` and `Start/PostIncomplete.lean`: Post's simple set is recursively
enumerable, its complement is infinite and meets no infinite r.e. set, and it is neither
computable nor many-one complete.  More generally, every simple set (r.e. with immune complement)
is neither computable nor many-one complete.
-/

#check @Lambda.Post.rePred_simpleSet
#check @Lambda.Post.simpleSet_compl_infinite
#check @Lambda.Post.simpleSet_meets_rePred
#check @Lambda.Post.not_computablePred_simpleSet
#check @Lambda.Post.simple_simpleSet
#check @Lambda.Post.Simple.not_computablePred
#check @Lambda.Post.exists_infinite_re_subset
#check @Lambda.Post.Simple.not_manyOneComplete
#check @Lambda.Post.not_manyOneReducible_haltK_simpleSet
#check @Lambda.Post.exists_rePred_not_computable_not_manyOneComplete

/-! ## Recursion theory: creative sets and Myhill's completeness theorem

`Start/PostCreative.lean`: the recursion theorem with parameters; a set whose complement is
productive is many-one complete (Myhill), so every creative set — the halting set in particular —
is many-one equivalent to the halting set and is not simple.  Conversely a many-one complete r.e.
set is creative, so for r.e. sets creativity and many-one completeness coincide.
-/

#check @Lambda.Post.exists_recursion_index
#check @Lambda.Post.creative_haltK
#check @Lambda.Post.manyOneReducible_of_productive_compl
#check @Lambda.Post.Creative.manyOneComplete
#check @Lambda.Post.Creative.manyOneEquiv_haltK
#check @Lambda.Post.creative_iff_manyOneComplete
#check @Lambda.Post.not_creative_simpleSet

/-! ## Recursion theory: the Rice–Shapiro theorem

`Start/RiceShapiro.lean`: an r.e. extensional class of r.e. sets is upward closed and finitely
generated — a set belongs to the class exactly when one of its finite subsets does.  Hence the
class of indices of the empty set, and the class of indices of the total functions, are not r.e.
-/

#check @Lambda.Post.rePred_extensional_mono
#check @Lambda.Post.rePred_extensional_finite_witness
#check @Lambda.Post.rice_shapiro
#check @Lambda.Post.not_rePred_emptyIndex
#check @Lambda.Post.not_rePred_totalIndex

/-! ## Recursion theory: the Myhill–Shepherdson theorem

`Start/EffectiveOperation.lean`: an **effective operation** is a partial computable function on
indices whose value depends only on the partial function named.  Nothing in that definition
restricts the algorithm to reading finitely much of its argument — it is handed a program, a
finite object determining the whole infinite graph — and yet it is forced to behave as if it
did.  An effective operation is **monotone** (`Lambda.Post.effop_mono`) and **compact**
(`Lambda.Post.effop_finite_witness`): a value it takes at an index is already taken at an index
of a finite restriction of the function named.  Together this is Scott continuity
(`Lambda.Post.effop_continuous`).  In particular an operation with a value at the nowhere-defined
function has that value everywhere (`Lambda.Post.effop_const_of_empty`), so no effective
operation can test its argument for divergence.  The proofs are those of Rice–Shapiro: from a
failure one builds a computable family of programs whose membership in the class
`{e | v ∈ Ψ e}` is exactly non-membership in the halting set.
-/

#check @Lambda.Post.phi
#check @Lambda.Post.ExtensionalOp
#check @Lambda.Post.exists_index_eval
#check @Lambda.Post.effop_mono
#check @Lambda.Post.effop_finite_witness
#check @Lambda.Post.effop_continuous
#check @Lambda.Post.effop_const_of_empty

/-! ## Recursion theory: the Scott–Curry theorem

`Start/ScottCurry.lean`: Curry's diagonal term separates nothing.  If two sets of lambda terms
are invariant under convertibility and each contains a closed term, then no computable predicate
on codes answers "yes" on all the codes of the first and "no" on all the codes of the second, so
the two code sets are recursively inseparable.  Scott's theorem, and with it Rice's theorem for
the lambda calculus, is the special case in which the second set is the complement of the first.
Concretely, the codes of the terms convertible with `church m` and those convertible with
`church n` are recursively inseparable whenever `m ≠ n`.
-/

#check @Lambda.scott_curry
#check @Lambda.scott_curry_codeSet
#check @Lambda.not_computablePred_codeSet_of_scott_curry
#check @Lambda.recursivelyInseparable_conv_church

/-! ## Recursion theory: Rice's theorem in effective form

`Start/RiceCreative.lean`: how hard is a convertibility-invariant code set?  If the set contains
no unsolvable term, the diagonal halting set reduces to it many-one — the reduction sends `n` to
the term that searches for a halting stage of the `n`-th machine on the input `n` and then
returns a fixed member of the set, which is unsolvable when the search never succeeds.  Hence
the complement of such a code set is not recursively enumerable, and the code set is creative as
soon as it is recursively enumerable.  Solvability, and convertibility with a Church numeral,
are instances.
-/

#check @Lambda.manyOneReducible_haltK_codeSet
#check @Lambda.not_rePred_compl_codeSet
#check @Lambda.creative_codeSet
#check @Lambda.manyOneReducible_haltK_codeSet_solvable
#check @Lambda.not_rePred_compl_codeSet_solvable
#check @Lambda.manyOneReducible_haltK_codeSet_conv_church

/-! ## Recursion theory: which lambda-calculus code sets are creative

`Start/CreativeCodeSets.lean`: the enumerability half.  Convertibility with a normal term is
reduction to it, so convertibility with a Church numeral is semi-decided by the leftmost run and
the corresponding code set is recursively enumerable; with the effective Rice theorem it is
therefore creative, hence many-one equivalent to Kleene's `K` and not simple.  The
lambda-calculus halting set and the set of codes converging to a numeral are creative for the
same reason, so all of these problems are many-one equivalent.
-/

#check @Lambda.rePred_codeSet_conv_church
#check @Lambda.creative_codeSet_conv_church
#check @Lambda.manyOneEquiv_codeSet_conv_church_haltK
#check @Lambda.creative_codeHasNormalForm
#check @Lambda.creative_codeConverges
#check @Lambda.manyOneEquiv_codeHasNormalForm_codeConverges

/-! ## Algorithmic information theory

`Start/KolmogorovPair.lean`: one half of the symmetry of information, `K(x, y) ≤ K(y) + K(x|y)`
up to an additive constant.

`Start/ChaitinIncompleteness.lean`: Chaitin's incompleteness theorem — a sound, recursively
enumerable system of assertions `K(x) > n` proves only finitely many of them, so from some
threshold on every true assertion `K(x) > c` is unprovable.

`Start/KolmogorovApprox.lean`: Kolmogorov complexity is upper semicomputable — the relation
`K(s) ≤ n` is recursively enumerable (while `n < K(s)` is not), and `K` is the pointwise infimum
of a primitive recursive, non-increasing family of stagewise approximations.

`Start/LevinKt.lean`: Levin complexity `Kt` and its invariance theorem.

`Start/KolmogorovTime.lean`: time-bounded Kolmogorov complexity `K^T` — the least size of a
closed term reducing to the numeral within `T` beta steps — as an instance of the description
systems: it decreases in `T`, lies between plain complexity `K` and the size of the numeral,
agrees with `K` from some bound on, is invariant under a change of interpreter up to an additive
constant and one extra step, is bounded below by Levin's `Kt` minus the logarithm of the bound,
and inherits the counting bound and incompressibility of `K`.

`Start/LevinSearch.lean`: Levin's universal search and its optimality — for any verifiable search
problem the universal search finds a verified answer within a constant factor of any single
program's running time.
-/

#check @Lambda.exists_const_kolm_pair_le
#check @Lambda.exists_const_kolm_pair_le_add
#check @Lambda.chaitin_incompleteness
#check @Lambda.exists_true_unprovable_kolm_lower_bound
#check @Lambda.rePred_kolm_le
#check @Lambda.not_rePred_lt_kolm
#check @Lambda.kolmAt_eventually_eq_kolm
#check @Lambda.kolm_eq_iInf_kolmAt
#check @Lambda.primrec_kolmAt
#check @Lambda.kt_le_ktWith
#check @Lambda.ktime_antitone
#check @Lambda.kolm_le_ktime
#check @Lambda.ktime_le_church
#check @Lambda.ktime_le_iff
#check @Lambda.exists_bound_ktime_eq_kolm
#check @Lambda.ktime_le_ktimeWith
#check @Lambda.ktimeWith_I_le_ktime
#check @Lambda.kt_le_ktime_add_log
#check @Lambda.exists_incompressible_ktime
#check @Lambda.kolm_le_kt
#check @Complexity.levinSearch_sound
#check @Complexity.levin_optimal

/-! ## Complexity: `SAT` and `CIRCUIT-SAT` are `NP`-complete, and P-uniform circuits

`Start/CookLevinNPHard.lean` is the Cook–Levin theorem in the form the library uses: `SAT` is
`NP`-hard, hence `NP`-complete, and `P = NP` iff `SAT ∈ P`.

`Start/CircuitSystem.lean`, `Start/CircuitSatLang.lean`, `Start/SatToCircuit.lean` and
`Start/SatToCircuitCob.lean` add a second `NP`-complete problem, `CIRCUIT-SAT`, with reductions in
both directions: the Tseitin translation reduces it to `SAT`, and the circuit built by the same
right-to-left scan that evaluates a `CNF` reduces `SAT` to it.

`Start/ThreeSat.lean` adds a third: **`k`-SAT** for every `k ≥ 3`, the words that decode to a
satisfiable `CNF` of width at most `k`.  The Tseitin translation has width three, so the term that
reduces `CIRCUIT-SAT` to `SAT` reduces it to `k`-SAT as well; membership in `NP` needs the
finite-state check that a word codes a `CNF` of that width.

`Start/NPInter.lean` closes `NP` under intersection: the witness is the pairing of the two
witnesses — the first component with every bit doubled, the marker `10`, then the second — whose
projections are finite-state transductions, hence Cobham terms.

`Start/PolyHierarchy.lean` defines `coNP` and the levels `Σₖᵖ`, `Πₖᵖ` of the polynomial hierarchy
(`Σ₀ᵖ = P`, `Σₖ₊₁ᵖ` the polynomially bounded existential quantifier over `Πₖᵖ`, on the same
pairing), proves `Σ₁ᵖ = NP`, and the two collapses: `NP = coNP` puts every level in `NP`, and
`P = NP` puts every level in `P`.

`Start/CookReckhow.lean` proves the Cook–Reckhow theorem: a propositional proof system is a
Cobham term whose range is exactly `UNSAT` (the codes of unsatisfiable CNFs), and `NP = coNP`
holds iff some proof system has polynomially short proofs of every unsatisfiable CNF.

`Start/AC0.lean` adds unbounded fan-in circuits (trees of `NOT` and list-`AND`/`OR` gates over
literals), their depth and size, negation normal form at no cost in depth, the merging of two
adjacent layers of the same kind, and the class `AC⁰` with its Boolean closure.

The remaining modules feed the reduction: renumbering variables of an encoded `CNF`
(`Start/CobhamShift.lean`, `Start/CircuitShift.lean`), and the P-uniformity of the circuit
families produced by the various devices — cellular automata, iterated stages, flat Cobham terms,
finite-state machines and Turing machines.
-/

#check @Complexity.npHard_SAT
#check @Complexity.npComplete_SAT
#check @Complexity.peqNP_iff_inP_SAT
#check @Complexity.CSAT_encCirc_wf
#check @Complexity.polyManyOne_CSAT_SAT
#check @Complexity.Sat.csat_satC_iff
#check @Complexity.Sat.eval_satCircTerm
#check @Complexity.polyManyOne_SAT_CSAT
#check @Complexity.npComplete_CSAT
#check @Complexity.Tseitin.length_le_three_of_mem_toCnf
#check @Complexity.Sat.inP_KCnfWord
#check @Complexity.Sat.inNP_KSAT
#check @Complexity.polyManyOne_CSAT_KSAT
#check @Complexity.npComplete_KSAT
#check @Complexity.npComplete_ThreeSAT
#check @Complexity.fstOf_pairW
#check @Complexity.sndOf_pairW
#check @Complexity.InNP.inter
#check @Complexity.inSigma_one_iff
#check @Complexity.inPi_one_iff
#check @Complexity.InNP.of_existsP
#check @Complexity.inNP_of_inSigma_of_NP_eq_coNP
#check @Complexity.inNP_of_inPi_of_NP_eq_coNP
#check @Complexity.ph_collapse_of_NP_eq_coNP
#check @Complexity.NP_eq_coNP_of_peqNP
#check @Complexity.inP_of_inSigma_of_peqNP
#check @Complexity.inP_of_inPi_of_peqNP
#check @Complexity.inCoNP_UNSAT
#check @Complexity.NP_eq_coNP_iff_inNP_UNSAT
#check @Complexity.inNP_UNSAT_of_polyBounded
#check @Complexity.polyBounded_of_inNP_UNSAT
#check (Complexity.cook_reckhow : (∀ L, Complexity.InNP L ↔ Complexity.InCoNP L) ↔
  ∃ f : Complexity.Cob, Complexity.IsProofSystem f ∧ Complexity.PolyBounded f)
#check @Complexity.ACCirc.eval_nnf
#check @Complexity.ACCirc.depth_nnf
#check @Complexity.ACCirc.size_nnf
#check @Complexity.ACCirc.noNot_nnf
#check @Complexity.ACCirc.eval_and_join
#check @Complexity.ACCirc.eval_or_join
#check @Complexity.ACCirc.depth_and_join_le
#check @Complexity.ACCirc.depth_or_join_le
#check @Complexity.ACCirc.size_and_join_le
#check @Complexity.ACCirc.size_or_join_le
#check @Complexity.InAC0.exists_noNot
#check @Complexity.InAC0.compl
#check @Complexity.InAC0.inter
#check @Complexity.InAC0.union
#check @Complexity.inAC0_someOne
#check @Complexity.inAC0_allOne
#check @Complexity.Sat.SAT_eval_shiftTerm
#check @Complexity.Sat.decode_eval_shiftTerm
#check @Complexity.CircCode.eval_shiftCircTerm
#check @Complexity.pUniformDecidable_someOne_of_ca
#check @Complexity.CircCode.out_sregC
#check @Complexity.polyManyOne_SAT_someOne_of_iter
#check @Complexity.sigUniformB_of_flatShape
#check @Complexity.pUniformDecidable_binDiv
#check @Complexity.pUniformDecidable_autoLang_of_state
#check @Complexity.pUniformDecidable_symLang_of_state
#check @Complexity.pUniformDecidable_someOne_of_tm

/-! ## Denotational semantics: the graph model and `D∞`

`Start/GraphNotFullyAbstract.lean`: the graph model is not fully abstract, and `D∞` identifies
strictly more terms than it does.

`Start/DinfTagBelowSound.lean`: **Wadsworth's theorem** — two closed terms are observationally
equivalent, by head normalisation, exactly when they have the same denotation in `D∞`.  The
semantic principle `ScottDinf.TagBelowSound`, which the earlier conditional statements of
`Start/DinfWadsworthSharp.lean` assumed, is proved there: the shape of a finite approximant
(`Start/ApproxShape.lean`) drives a size induction (`ScottDinf.le_ddenot_of_not_tagFail_approx`)
whose only non-structural case, a variable against an infinite η-expansion, is settled by
`Start/DinfTagBelow.lean`.

`Start/DinfEtaLimit.lean`: the infinite η-expansion of the identity, `J = Θ (λ j x y. x (j y))`,
denotes the identity in `D∞`, although it is not β-convertible to it; the two η-limit equations
characterise the identity of `D∞`.
-/

#check @GraphNotFullyAbstract.graph_not_fully_abstract
#check @GraphNotFullyAbstract.dinf_identifies_more_than_graph
#check @ScottDinf.obsEqHnf_iff_ddenot_eq_of_tagBelowSound
#check @ScottDinf.tagBelowSound
#check @ScottDinf.le_ddenot_of_not_tagFail_approx
#check @ScottDinf.le_ddenot_of_not_tagFail_var
#check @ScottDinf.separatesApprox
#check @ScottDinf.ddenot_le_iff_not_tagFail_unconditional
#check @ScottDinf.obsEqHnf_iff_ddenot_eq
#check @ScottDinf.obsEqHnf_iff_not_tagFail
#check @Lambda.approx_direct_shape
#check @ScottDinf.not_ddenot_le_of_tagFail
#check @ScottDinf.eq_dId_of_eta_fixpoint
#check @ScottDinf.ddenot_Jterm_eq_ddenot_id
#check @ScottDinf.not_conv_Jterm_I

/-! ## βη-reduction of the untyped calculus

`Start/LambdaEta.lean`, `Start/LambdaBetaEta.lean`: η-reduction of the untyped calculus
terminates (`Lambda.exists_etaNf`) and is strongly confluent
(`Lambda.etaReduces_church_rosser`); it commutes with β-reduction
(`Lambda.reduces_etaReduces_commute`), and the Hindley–Rosen argument then yields the
**Church–Rosser theorem for βη** (`Lambda.betaEta_church_rosser`), so βη-convertible terms have a
common reduct (`Lambda.betaEtaConv.common_reduct`).  Confluence of β
(`Lambda.confluence_theorem`) and of η separately would not suffice: the union of two confluent
relations need not be confluent, and `Start/LambdaPiEta.lean` exhibits exactly that failure for
the *annotated* terms of `λΠ`.

`Start/LambdaEtaPostpone.lean`: **η can be postponed** — an η-reduction followed by a
β-reduction can be rearranged into a β-reduction followed by an η-reduction
(`Lambda.etaReduces_postpone`), so βη-reduction is exactly `β*` followed by `η*`
(`Lambda.betaEtaReduces_iff`).  The local diagram holds only for a *parallel* η-step
(`Lambda.etaPar`), because a β-redex can be created by a tower of η-expansions.
-/

#check @Lambda.etaReduces_church_rosser
#check @Lambda.exists_etaNf
#check @Lambda.reduces_etaReduces_commute
#check @Lambda.betaEta_church_rosser
#check @Lambda.betaEtaConv.common_reduct
#check @Lambda.betaEtaNf_unique
#check @Lambda.etaReduces_postpone
#check @Lambda.betaEtaReduces_iff

/-! ## Dependent types

`Start/LambdaPiConsistent.lean`: `λΠ` is consistent — the empty context types no variable.

`Start/LambdaPiTypeUnique.lean`: `λΠ` is a **functional** pure type system — two types of the same
term are convertible, so a term is typed by at most one sort, and convertible types of the
syntactic model are equal.

`Start/LambdaPiInfer.lean`: type checking and type inference for `λΠ` are decidable, as running
`Decidable` instances.

`Start/LambdaPiInitial.lean`: **initiality** — the interpretation of `λΠ` in an arbitrary model
with injective products exists and is unique on derivable judgements, and assembles into a
morphism of categories with attributes out of the syntactic model, one that preserves the
universe, the dependent products over it and the codes for those products
(`Start/LambdaPiInitialUniv.lean`), hence compares the two models *as models of `λΠ`* and not
merely as categories with attributes.

`Start/LambdaPiEta.lean`: η-reduction of `λΠ` is confluent and terminating, but **βη-reduction on
raw terms is not confluent**: βη-conversion identifies two abstractions that differ only in their
domain annotation, and Nederpelt's term `λ(x : ∗). ((λ(y : □). y) x)` has two distinct βη-normal
reducts.  This is why the conversion of the calculus is β-only, and why η can enter only through
the *typed* conversion of a model.

`Start/LambdaPiEtaPostpone.lean`: **η can be postponed** — a βη-reduction of `λΠ` is always a
β-reduction followed by an η-reduction (`LambdaPi.betaEtaRed_iff`).  The proof contracts a whole
tower of η-expansions at once, through a parallel η-reduction, which is what repairs the local
diagram that one-step η fails.  Together with β-strong normalization and the fact that an η-step
shrinks a term, postponement gives **strong normalization of `βη`** on typable terms
(`LambdaPi.Typing.betaEta_sn`), so every typable term has a βη-normal form.

`Start/LambdaPiEtaConfluent.lean`: the failure of confluence above is *only* about the domain
annotations.  Erasing every annotation to a fixed dummy sort (`LambdaPi.eraseAnn`), β and η
strongly commute — the critical case, a β-redex directly under an η-redex, is exactly the one
Nederpelt's term refutes for arbitrary annotations — hence `βη` is confluent on erased terms
(`LambdaPi.erased_betaEta_church_rosser`).  Since every term is βη-convertible to its erasure,
two raw terms are βη-convertible exactly when their erasures have a common βη-reduct
(`LambdaPi.betaEtaConv_iff_join`): **Church–Rosser holds for `λΠ` modulo annotations**.  The
consequences the conversion rule needs follow for the η-extended conversion as well: distinct
sorts stay distinct, no sort is convertible to a product, and products are injective in both
arguments.

`Start/Rewriting.lean`: the confluence combinators of all the calculi, proved once for an
arbitrary relation `r : α → α → Prop`.  The reflexive–transitive closure `Rewriting.Star`, the
transitive closure, the union and the generated conversion, with the closure API; the diamond
property implies the strip lemma and confluence (`Rewriting.confluent_of_diamond`); for a
confluent relation conversion is joinability (`Rewriting.conv_iff_joins_of_confluent`); strong
commutation implies commutation of the closures (`Rewriting.commute_of_stronglyCommute`) and two
confluent commuting relations have a confluent union — **Hindley–Rosen**
(`Rewriting.confluent_alt_of_commute`); local postponement through a parallel relation implies
postponement, so that a mixed reduction factors as `r*` then `s*`
(`Rewriting.star_alt_iff_of_postpones`); a relation decreasing a natural-number measure terminates,
and termination transfers to a union along postponement (`Rewriting.sn_alt_of_postponesPlus`); and
**Newman's lemma**, that a terminating locally confluent relation is confluent
(`Rewriting.confluent_of_newman`).  A calculus keeps its own inductive closure and needs only a
bridging lemma `Red t u ↔ Star Step t u` to use all of this.

`Start/LambdaPiModelHom.lean`, `Start/CwaMorVal.lean`, `Start/LambdaPiInterpTransport.lean`:
**the interpretation is natural in the model** — a morphism of models of `λΠ` (a morphism of the
underlying categories with attributes preserving the universe, the products over the small types,
their codes, abstraction and application) carries the interpretation in the source to the
interpretation in the target, for types, for terms and hence for contexts.

`Start/LambdaPiCtxConv.lean`, `Start/LambdaPiSelfIso.lean`, `Start/LambdaPiSelfMor.lean`: **the
syntax of `λΠ` interprets itself by the identity** — a conversion of contexts is an isomorphism of
the syntactic category, the object interpreting a context is isomorphic to that context, and the
self-interpretation is isomorphic, as a morphism of categories with attributes, to the identity
(`LambdaPiSelf.selfIso`).  Transported along the naturality of the interpretation, this gives the
existence half of bi-initiality: every morphism of *models of `λΠ`* out of the syntactic model is
isomorphic to the canonical interpretation (`LambdaPiSelf.isoModelHom`), and between two such
1-cells there is exactly one 2-cell (`LambdaPiSelf.nonempty_unique_twoCell_modelHom`).

`Start/LambdaPiInitialApp.lean`, `Start/LambdaPiInitialModelHom.lean`: **the interpretation is
itself a morphism of models** — application is preserved (`LambdaPiInitial.tmMap_appQ`), the last
clause a morphism of models asks for, so the comparison morphism out of the syntax is a
`LambdaPi.ModelHom` (`LambdaPiInitial.modelHom`).  With the contractibility above, the syntactic
model is **bi-initial** among the models of `λΠ` with injective products
(`LambdaPiInitial.biInitial_syntacticModel`).  The restriction to structure-preserving 1-cells is
necessary:
`LambdaPiBiInitial.not_biInitial_syntacticCModel` shows the syntactic model is not bi-initial among
all coherent models.

`Start/CwaLcccOfPi.lean`: **the converse of the strictification** — a natural Π-structure on the
local-universe model `Cwa.ofPullbacks C` of a category with pullbacks makes `C` locally cartesian
closed (`LcccPullbacks.ofNaturalPiStruct`), so for a category with pullbacks and binary products
the two structures are equivalent (`Cwa.nonempty_naturalPiStruct_ofPullbacks_iff`).  A morphism is
a type, a slice object over its domain is a type over the extended context, and the display map of
their dependent product is the pushforward; naturality of the transposition is the substitution law
of abstraction.

`Start/CwaPiType.lean`, `Start/CwaTypeModelSigma.lean`, `Start/CwaUnivMorLocal.lean`: the
set-theoretic models — the local-universe model of `Type u` has a natural Π-structure, the
universe of small types is closed under dependent sums, and every morphism of a category with
pullbacks is a universe in the strictified model.
-/

#check @LambdaPi.EtaRed.church_rosser
#check @LambdaPi.exists_etaNf
#check @LambdaPi.betaEtaConv_lam_annot
#check @LambdaPi.not_church_rosser_betaEta
#check @LambdaPi.not_typing_var_zero
#check @LambdaPi.Typing.conv_type
#check @LambdaPi.Typing.srt_unique
#check @LambdaPiFull.tyMk_eq_of_conv
#check @LambdaPi.decidableTypable
#check @LambdaPi.decidableTyping
#check @LambdaPi.interp_exists_unique
#check @LambdaPiInitial.functor
#check @LambdaPiInitial.mor
#check @LambdaPiInitial.mor_preservesUniverse
#check @LambdaPiInitial.mor_preservesSmallPi
#check @LambdaPiInitial.mor_preservesPiClosed
#check @LambdaPi.ModelHom
#check @LambdaPi.ModelHom.varVal_map
#check @LambdaPi.TyI.map
#check @LambdaPi.TmI.map
#check @LambdaPi.CtxI.map
#check @LambdaPiSelf.objIso
#check @LambdaPiSelf.selfIso
#check @LambdaPiSelf.isoModelHom
#check @LambdaPiSelf.nonempty_unique_twoCell_modelHom
#check @LambdaPiInitial.tmMap_appQ
#check @LambdaPiInitial.modelHom
#check @LambdaPiInitial.biInitial_syntacticModel
#check @LcccType.luNaturalPiStruct
#check @CwaTypeModel.codeSigma
#check @CwaTypeModel.modelSigma
#check @CwaUniv.preservesUniverseOfHom

/-! ## Intersection types and the filter model

`Start/IntersectionTypes.lean`: the strict intersection type assignment system `λ∩`, whose
strict types are literally the tokens of the graph model.

`Start/FilterModel.lean`: **the graph model is the filter model** — a strict type is assignable
to a term in a basis exactly when the corresponding token belongs to the term's denotation
(`Inter.deriv_iff_mem_denot`).  Subject reduction and subject expansion are immediate, and
typability coincides with head normalisability, hence with solvability
(`Inter.typable_iff_hasHnf`, `Inter.typable_iff_solvable`): "syntactically typable" and
"semantically different from the empty denotation" are the same statement.

`Start/IntersectionNormalization.lean`: **the Coppo–Dezani normalisation theorem** — a term is
typable with an `ω`-free type in an `ω`-free basis exactly when it has a β-normal form
(`Inter.properTypable_iff_hasNormalForm`), and the inclusion is strict
(`Inter.exists_typable_not_properTypable`).
-/

#check @Inter.Deriv
#check @Inter.deriv_iff_mem_denot
#check @Inter.typeSet_eq_denot
#check @Inter.deriv_reduces
#check @Inter.deriv_expansion
#check @Inter.deriv_conv
#check @Inter.typable_iff_hasHnf
#check @Inter.typable_iff_denot_ne_empty
#check @Inter.typable_iff_solvable
#check @Inter.not_typable_omega
#check @Inter.Proper
#check @Inter.hasNormalForm_of_properDeriv
#check @Inter.properDeriv_of_hasNormalForm
#check @Inter.properTypable_iff_hasNormalForm
#check @Inter.exists_typable_not_properTypable

/-! ## Multi types: intersection types that count

`Start/MultiTypes.lean`: the **non-idempotent** intersection types of de Carvalho.  An
intersection is a finite *multiset* of strict types rather than a set, so nothing may be
duplicated for free and each derivation carries a size.  Contexts are outputs, not inputs: there
is no weakening, and an application sums the contexts of its premises.

The engine is the **quantitative substitution lemma** `Multi.substitution`: a derivation of
`M` of size `n` using the multi type `a` at `x`, together with a derivation list for `a` of total
size `m`, yields a derivation of `M[N/x]` of size `p` with `p + |a| = n + m`.  From it,
`Multi.subject_reduction_hstep` shows a head step **strictly decreases** the size of the
derivation, which turns typability into a quantitative statement: `Multi.hnIn_of_deriv` says a
derivation of size `n` reaches a head normal form within `n` head steps, so the type system does
not merely certify termination, it bounds the running time.  Conversely
`Multi.typable_of_isHnf` types every head normal form, and `Multi.not_typable_omega` rules out
`Ω`.

Subject *expansion* is not proved, so de Carvalho's exact equality between derivation size and
head reduction length is not claimed here — only the upper bound.
-/

#check @Multi.Deriv
#check @Multi.substitution
#check @Multi.subject_reduction_hstep
#check @Multi.hasHnf_of_typable
#check @Multi.hnIn_of_deriv
#check @Multi.typable_of_isHnf
#check @Multi.not_typable_omega

/-! ## The lattice of λ-theories

`Start/LambdaTheory.lean`: λ-theories, and the classical chain `B ⊊ Th(𝒫ω) ⊊ Th(D∞) = H*`.
The first inclusion is strict because the graph model equates the unsolvable terms `Ω` and `Ω I`,
which are not β-convertible; the second because `D∞` validates η and the graph model does not;
and the last equality is Wadsworth's theorem.

`Start/InfiniteBohmTree.lean`: the infinite Böhm tree of a term, presented as the directed set of
the direct approximants of its reducts.  Böhm tree equality is an equivalence relation containing
β-conversion strictly and contained in the theory of the graph model.
-/

#check @Lambda.LambdaTheory
#check @Lambda.LambdaTheory.beta
#check @Lambda.LambdaTheory.graph
#check @Lambda.LambdaTheory.dinf
#check @Lambda.LambdaTheory.hstar
#check @Lambda.LambdaTheory.beta_le
#check @Lambda.LambdaTheory.beta_lt_graph
#check @Lambda.LambdaTheory.graph_lt_dinf
#check @Lambda.LambdaTheory.dinf_eq_hstar_closed
#check @Lambda.LambdaTheory.theory_chain
#check @Lambda.LambdaTheory.not_conv_omega_app_omega_I
#check @Lambda.BohmTree
#check @Lambda.BohmEq
#check @Lambda.approx_direct_trans
#check @Lambda.bohmEq_of_conv
#check @Lambda.graph_of_bohmEq
#check @Lambda.exists_bohmEq_not_conv
#check @Lambda.bohmEq_between_beta_and_graph

/-! ## λ-models and reflexive objects: the Scott–Koymans correspondence

`Start/LambdaModel.lean`: the Meyer–Scott axioms of a λ-model, and everything derived from them
— the lifting and substitution lemmas, soundness for β, the combinatory structure, and
extensionality as the validity of η.  `Start/LambdaModelInstances.lean` exhibits the three models
this library builds — the graph model `𝒫ω`, the inverse limit `D∞` and the filter model of the
intersection type system — as instances of that one definition, so their theories are entries in
the lattice above.

`Start/KaroubiLambda.lean`: the **Karoubi envelope** of a λ-model — objects the idempotents
`a ∘ a = a`, morphisms the elements absorbed on both sides — is a cartesian closed category, and
the object `D = λz. z` is **reflexive** in it: `D ⇒ D` is a retract of `D`.

`Start/ReflexiveCcc.lean`: conversely, a reflexive object in an arbitrary cartesian closed
category interprets the untyped terms as morphisms `X ⟶ D` in environments of generalized
elements, and that interpretation is natural in the stage and sound for β-conversion.
`Start/ReflexiveType.lean` is the case of the category of sets, where the interpretation is a
λ-model on the nose, and `Start/ScottKoymans.lean` puts the two directions together and reads off
the λ-theory of a reflexive object.
-/

#check @Lambda.LambdaModel
#check @Lambda.LambdaModel.interp_subst
#check @Lambda.LambdaModel.interp_conv
#check @Lambda.LambdaModel.interp_eta_of_extensional
#check @Lambda.LambdaModel.theory
#check @GraphModel.model
#check @GraphModel.theory_model_eq
#check @ScottDinf.model
#check @ScottDinf.theory_model_eq
#check @Inter.typeSet_eq_model_interp
#check @Lambda.SetReflexive.toModel
#check @Lambda.LambdaModel.karoubiCartesianMonoidal
#check @Lambda.LambdaModel.karoubiMonoidalClosed
#check @Lambda.LambdaModel.reflexive_dRet
#check @Lambda.LambdaModel.toReflexiveObject
#check @ReflexiveCcc.ReflexiveObject
#check @ReflexiveCcc.ReflexiveObject.interp
#check @ReflexiveCcc.ReflexiveObject.interp_reindex
#check @ReflexiveCcc.ReflexiveObject.interp_beta
#check @ReflexiveCcc.ReflexiveObject.interp_conv
#check @ReflexiveCcc.ReflexiveObject.interp_eta_of_iso
#check @ReflexiveCcc.ReflexiveObject.theory

/-! ## Degrees of unsolvability and recursive inseparability

`Start/OracleUniversal.lean`: the relativised enumeration theorem — the partial function
`(e, x) ↦ Φ_e^A(x)` is itself recursive in `A`, so `Φ^A` has a universal index, and the Turing
jump of `A` is recursively enumerable in `A`.

`Start/OracleJoin.lean`: the join of two oracles is the least upper bound of both in the Turing
ordering, so the Turing degrees form an upper semilattice.

`Start/OracleCone.lean`: each oracle computes only countably many partial functions, so there are
uncountably many Turing degrees.

`Start/JumpSigmaOne.lean`: the jump is `Σ₁`-hard, uniformly in the oracle — one computable
reduction sends an r.e. predicate into `A'` for every oracle `A` at once — so every r.e. predicate
is decidable relative to `∅'`.

`Start/JumpApprox.lean`, `Start/LimitLemma.lean`: **Shoenfield's limit lemma** — a set of numbers
is the pointwise limit of a computable sequence of guesses exactly when it is computable from the
halting oracle `∅'`.  Hence every r.e. set is limit computable, and `∅''` is not.

`Start/ArithHierarchy.lean`: the arithmetical hierarchy `Σ⁰ₙ`, `Π⁰ₙ`, `Δ⁰ₙ`, built from the
alternating quantifier prefix over a computable matrix: the prefix dualises, substituting a
computable function into the base argument stays in the class, `Σ⁰ₙ ∪ Π⁰ₙ ⊆ Δ⁰ₙ₊₁`, each level is
closed under conjunction and disjunction, and `Σ⁰ₙ₊₁`, `Π⁰ₙ₊₁` under their own quantifier.  At the
bottom, `Δ⁰₁` is the computable predicates, `Σ⁰₁` the recursively enumerable ones and `Π⁰₁` the
co-r.e. ones.

`Start/PostTheoremTwo.lean`: **Post's theorem at level two** — a predicate is `Δ⁰₂` exactly when it
is the pointwise limit of a computable sequence of guesses, hence (by the limit lemma) exactly
when it is decidable from `∅'`.

`Start/ArithHierarchyProper.lean`: **the arithmetical hierarchy is proper**.  Every level `n + 1`
has a universal predicate — at level one the numbering of the r.e. sets, and one level up by
negating and prefixing an existential quantifier — and the diagonal complement of a universal
`Σ⁰ₙ₊₁` predicate is `Π⁰ₙ₊₁` but not `Σ⁰ₙ₊₁`.  Hence no level equals its own dual, no level is
closed under complement, and each of the three families `Σ⁰ₙ`, `Π⁰ₙ`, `Δ⁰ₙ` grows strictly with
`n`.  The union of the levels — the arithmetical predicates — has no universal predicate at all.

`Start/ArithBounded.lean`: **bounded quantifiers do not raise the level**.  For a computable
bound `b`, each of `Σ⁰ₙ` and `Π⁰ₙ` is closed under `∀ y < b x` and `∃ y < b x`.  The level-zero
case is a primitive recursion over the bound; the induction step uses the collection principle —
finitely many witnesses below a bound can be packed into a single coded list — to pull a bounded
universal quantifier past an existential one, while a bounded existential is absorbed directly
into the outermost existential quantifier.

`Start/ArithComplete.lean`: **completeness at a level of the hierarchy**.  Every level is closed
downwards under many-one reducibility, so it makes sense to call a predicate complete for a level
when it lies in the level and every predicate of the level reduces to it.  The universal
predicates of `Start/ArithHierarchyProper.lean` are complete — hard already for *one-one*
reducibility, by the reduction `x ↦ ⟨e, x⟩` — so every level `n + 1` has complete predicates on
both the `Σ` and the `Π` side.  Complementation exchanges the two notions, completeness travels
upwards along reductions, and any two complete predicates for a level are many-one equivalent.
On the negative side a `Σ⁰ₙ₊₁`-complete predicate is not `Π⁰ₙ₊₁`, not `Δ⁰ₙ₊₁` and not `Σ⁰ₙ`, and in
particular is never computable.  At level one this recovers the halting problem: the set of codes
of terms with a normal form is `Σ⁰₁`-complete, and its complement `Π⁰₁`-complete.  Finally the
union of all levels has no complete predicate at all.

`Start/ArithIndexSets.lean`: **totality is `Π⁰₂`-complete**.  The set of indices whose partial
recursive function is total is `Π⁰₂` — "for every argument there is a halting stage" — and hard
for `Π⁰₂` already under one-one reducibility: a `Π⁰₂` predicate `∀ y, Q ⟨x, y⟩` with `Q`
recursively enumerable is reduced by the s-m-n theorem to the totality of the function that
searches for the enumeration of `⟨x, y⟩`.  Hence totality is not `Σ⁰₂`, not `Δ⁰₂`, neither
recursively enumerable nor co-recursively-enumerable, and its complement is `Σ⁰₂`-complete.  The
halting problem reduces to it but not conversely, so totality is strictly harder than halting.

`Start/Inseparable.lean`: the two halves of the diagonal are disjoint recursively enumerable sets
that no decidable set separates.

`Start/MyhillIso.lean`: one-one equivalent sets of numbers are recursively isomorphic — a
computable bijection of `ℕ` carries one onto the other — and conversely.

`Start/CreativeIso.lean`: a productive set has an injective production function, so a creative set
is one-one complete and therefore recursively isomorphic to Kleene's `K`; conversely a set
recursively isomorphic to `K` is creative, and any two creative sets are recursively isomorphic.
-/

#check @Lambda.Oracle.recursiveIn_universal
#check @Lambda.Oracle.exists_universal_index
#check @Lambda.Oracle.jump_re_in
#check @Lambda.Oracle.joinOracle
#check @Lambda.Oracle.turingReducible_joinOracle_left
#check @Lambda.Oracle.turingReducible_joinOracle_right
#check @Lambda.Oracle.joinOracle_least
#check @Lambda.Oracle.turingDegree_isLUB_join
#check @Lambda.Oracle.countable_cone
#check @Lambda.Oracle.not_countable_turingDegree
#check @Lambda.Oracle.exists_index_repred
#check @Lambda.Oracle.manyOneReducible_jump
#check @Lambda.Oracle.turingReducible_jumpChar_of_repred
#check @Lambda.Oracle.turingReducible_haltingOracle_of_repred
#check @Lambda.Oracle.LimitComputable
#check @Lambda.Oracle.limitComputable_of_turingReducible
#check @Lambda.Oracle.turingReducible_of_limitComputable
#check @Lambda.Oracle.limitComputable_iff_turingReducible_haltingOracle
#check @Lambda.Oracle.limitComputable_of_repred
#check @Lambda.Oracle.not_limitComputable_jumpChar_haltingOracle
#check @Lambda.Arith.SigmaAt
#check @Lambda.Arith.PiAt
#check @Lambda.Arith.DeltaAt
#check @Lambda.Arith.piAt_iff_sigmaAt_not
#check @Lambda.Arith.SigmaAt.of_piAt
#check @Lambda.Arith.sigmaAt_succ_iff
#check @Lambda.Arith.SigmaAt.and
#check @Lambda.Arith.SigmaAt.or
#check @Lambda.Arith.SigmaAt.exists
#check @Lambda.Arith.PiAt.forall
#check @Lambda.Arith.sigmaAt_zero_iff
#check @Lambda.Arith.sigmaAt_one_iff
#check @Lambda.Arith.piAt_one_iff
#check @Lambda.Arith.deltaAt_one_iff
#check @Lambda.Arith.LimitComputablePred
#check @Lambda.Arith.deltaAt_two_iff_limitComputablePred
#check @Lambda.Arith.deltaAt_two_iff_turingReducible_haltingOracle
#check @Lambda.Arith.UnivSigma
#check @Lambda.Arith.UnivPi
#check @Lambda.Arith.univSigma_one
#check @Lambda.Arith.exists_univSigma
#check @Lambda.Arith.UnivSigma.not_sigmaAt_diag
#check @Lambda.Arith.exists_piAt_not_sigmaAt
#check @Lambda.Arith.exists_sigmaAt_not_piAt
#check @Lambda.Arith.sigmaAt_ne_piAt
#check @Lambda.Arith.exists_sigmaAt_not_deltaAt
#check @Lambda.Arith.sigmaAt_proper
#check @Lambda.Arith.piAt_proper
#check @Lambda.Arith.deltaAt_proper
#check @Lambda.Arith.Arithmetical
#check @Lambda.Arith.exists_arithmetical_not_sigmaAt
#check @Lambda.Arith.not_exists_univ_arithmetical
#check @Lambda.Arith.computablePred_ball_lt
#check @Lambda.Arith.computablePred_bex_lt
#check @Lambda.Arith.exists_code_of_ball_exists
#check @Lambda.Arith.SigmaAt.ball_lt
#check @Lambda.Arith.SigmaAt.bex_lt
#check @Lambda.Arith.PiAt.ball_lt
#check @Lambda.Arith.PiAt.bex_lt
#check @Lambda.Arith.SigmaAt.of_manyOne
#check @Lambda.Arith.PiAt.of_manyOne
#check @Lambda.Arith.DeltaAt.of_manyOne
#check @Lambda.Arith.SigmaComplete
#check @Lambda.Arith.PiComplete
#check @Lambda.Arith.UnivSigma.oneOne_hard
#check @Lambda.Arith.UnivSigma.sigmaComplete
#check @Lambda.Arith.UnivPi.piComplete
#check @Lambda.Arith.exists_sigmaComplete
#check @Lambda.Arith.exists_piComplete
#check @Lambda.Arith.exists_sigmaOneOneComplete
#check @Lambda.Arith.exists_piOneOneComplete
#check @Lambda.Arith.SigmaComplete.compl
#check @Lambda.Arith.PiComplete.compl
#check @Lambda.Arith.SigmaComplete.of_manyOne
#check @Lambda.Arith.SigmaComplete.manyOneEquiv
#check @Lambda.Arith.SigmaComplete.not_piAt
#check @Lambda.Arith.SigmaComplete.not_deltaAt
#check @Lambda.Arith.SigmaComplete.not_sigmaAt_lower
#check @Lambda.Arith.PiComplete.not_sigmaAt
#check @Lambda.Arith.SigmaComplete.not_computablePred
#check @Lambda.Arith.sigmaComplete_one_codeHasNormalForm
#check @Lambda.Arith.sigmaComplete_one_codeConverges
#check @Lambda.Arith.piComplete_one_not_codeHasNormalForm
#check @Lambda.Arith.not_exists_arithmetical_complete
#check @Lambda.Arith.Tot
#check @Lambda.Arith.piAt_two_tot
#check @Lambda.Arith.piAt_two_le_one_tot
#check @Lambda.Arith.tot_piComplete
#check @Lambda.Arith.notTot_sigmaComplete
#check @Lambda.Arith.not_sigmaAt_two_tot
#check @Lambda.Arith.not_deltaAt_two_tot
#check @Lambda.Arith.not_rePred_tot
#check @Lambda.Arith.not_rePred_compl_tot
#check @Lambda.Arith.not_computablePred_tot
#check @Lambda.Arith.haltK_le_tot
#check @Lambda.Arith.not_manyOne_tot_haltK
#check @Lambda.Inseparable.diag_disjoint
#check @Lambda.Inseparable.rePred_leftDiag
#check @Lambda.Inseparable.rePred_rightDiag
#check @Lambda.Inseparable.no_computable_separation
#check @Lambda.Inseparable.not_computablePred_leftDiag
#check @Lambda.Inseparable.not_computablePred_rightDiag
#check @Lambda.Myhill.RecIso
#check @Lambda.Myhill.recIso_of_oneOneEquiv
#check @Lambda.Myhill.oneOneEquiv_of_recIso
#check @Lambda.Myhill.recIso_iff_oneOneEquiv
#check @Lambda.Post.exists_injective_productive
#check @Lambda.Post.oneOneReducible_of_productive_compl
#check @Lambda.Post.Creative.oneOneComplete
#check @Lambda.Post.Creative.recIso_haltK
#check @Lambda.Post.Creative.recIso
#check @Lambda.Post.creative_iff_oneOneComplete
#check @Lambda.Post.creative_iff_recIso_haltK
#check @Lambda.recIso_codeSet_conv_church_haltK

/-!
### The 2-category of models, and the rigidity of the interpretation of `λΠ`

`Start/CwaTwoCell.lean`, `Start/CwaBicat.lean` and `Start/CwaBiInitial.lean` add the second
dimension to the models of a dependent type theory: 2-cells between morphisms, the strict
2-category they form, bi-initial objects of a bicategory, and the rigidity of the 2-cells out of
the syntactic model of `λΠ` — a 2-cell is determined by its component at the empty context, so
there is at most one 2-cell into a morphism sending the empty context to a terminal object.

`Start/CwaTwoCellUniv.lean` shows that a 2-cell transports the whole structure an interpretation
of `λΠ` has to respect: the action on terms and on codes, and hence preservation of the universe,
of the dependent products over the small types and of their codes.  The consequence is a
**necessary condition** for a 1-cell out of the syntactic model to be the canonical
interpretation: any 1-cell isomorphic to it preserves the universe and sends the empty context to
a terminal object.
-/

#check @Cwa.TwoCell
#check @Cwa.morCategory
#check @Cwa.TwoCell.whisker_exchange
#check @Cwa.TwoCell.isIso_of_isIso_nat
#check @Cwa.TwoCell.app_ext
#check @Cwa.CModel.instBicategory
#check @Cwa.CModel.instStrict
#check @CategoryTheory.Bicategory.BiInitial
#check @CategoryTheory.Bicategory.BiInitial.nonempty_iso
#check @CategoryTheory.Bicategory.BiInitial.nonempty_equiv
#check @LambdaPiBiInitial.app_eq_of_app_empty
#check @LambdaPiBiInitial.subsingleton_twoCell
#check @LambdaPiBiInitial.nonempty_iso_mor_iff
#check @Cwa.TwoCell.tmMap_eq
#check @Cwa.TwoCell.codeMap_eq
#check @Cwa.TwoCell.preservesUniverse
#check @Cwa.TwoCell.preservesSmallPi
#check @Cwa.TwoCell.preservesPiClosed
#check @LambdaPiBiInitial.preservesUniverse_of_twoCell
#check @LambdaPiBiInitial.isTerminal_empty_of_iso
#check @LambdaPiBiInitial.iso_mor_necessary

/-!
### Strictification is a functor

`Start/CwaStrictFunctor.lean` closes the gap between the two halves of the strictification: a
category with pullbacks is a model of a dependent type theory (`Cwa.ofPullbacks`) and a
pullback-preserving functor is a morphism of the resulting models
(`Cwa.morOfPullbackPreserving`), and these two constructions agree with identities and composites
— the comparison isomorphism of an extended context is the canonical map between two pullbacks,
hence the identity for the identity functor and a composite for a composite.  Categories with
pullbacks and pullback-preserving functors are therefore a category (`Cwa.PbCat`) and
strictification an honest functor from it to the category of models (`Cwa.strictification`).
This is the 1-categorical skeleton of the passage from locally cartesian closed categories to
models of `λΠ`.
-/

#check @Cwa.luExtIso_id
#check @Cwa.luExtIso_comp
#check @Cwa.morOfPreservesPullbacks_id
#check @Cwa.morOfPreservesPullbacks_comp
#check @Cwa.PbCat.instCategory
#check @Cwa.strictification

/-!
### Strictification is a strict section, and it is rigid in the 2-dimensional direction

`Start/CwaStrictSection.lean` reads off the category of contexts of a model functorially
(`Cwa.Model.ctx`) and proves that the round trip through strictification is the underlying-category
functor of `Cwa.PbCat` *on the nose* (`Cwa.strictification_comp_ctx`).  Strictification is
therefore faithful, and it reflects isomorphisms: a pullback-preserving functor whose induced
morphism of models is invertible is already an isomorphism of categories with pullbacks, because
the underlying functor of the inverse morphism is a strict two-sided inverse, hence half of an
equivalence, hence preserves pullbacks.

`Start/CwaStrictRigid.lean` shows that the passage cannot be made 2-functorial for the 2-cells of
`Start/CwaTwoCell.lean`.  A type of a strictified model is a whole local universe, so a 2-cell
between strictified morphisms must carry the local universe of an identity map to that of the
other morphism; this forces the two functors to agree on objects and pins the component of the
2-cell down to the transport along that equality.  Hom-categories of strictified morphisms are
thus discrete, while the natural transformation `Cwa.coyonedaConst` between two
pullback-preserving endofunctors of `Type` admits no 2-cell at all between the induced morphisms
of models.

`Start/CwaLaxTwoCell.lean` and `Start/CwaStrictLax.lean` carry out the weakening this forces.  A
**lax 2-cell** replaces the equality of types of a 2-cell by a map of extended contexts over the
base; a strict 2-cell is the special case of the transport (`Cwa.TwoCell.toLax`), and lax 2-cells
still have identities and vertical composition.  For them the 2-dimensional structure survives: a
natural transformation of pullback-preserving functors induces a lax 2-cell
(`Cwa.laxTwoCellOfNatTrans`), functorially (`Cwa.laxTwoCellOfNatTrans_id`,
`Cwa.laxTwoCellOfNatTrans_comp`), so strictification is 2-functorial for the lax 2-cells; in
particular `Cwa.coyonedaConst`, which admits no strict 2-cell, does induce a lax one
(`Cwa.nonempty_laxTwoCell_id_coyoneda`).

`Start/CwaLaxCategory.lean` checks that the lax 2-cells really organize the morphisms of models
into a category: vertical composition of lax 2-cells is associative and unital
(`Cwa.LaxTwoCell.vcomp_assoc`, `Cwa.LaxTwoCell.id_vcomp`, `Cwa.LaxTwoCell.vcomp_id`), so the
morphisms `T ⟶ S` and the lax 2-cells between them form a category (`Cwa.laxMorCategory`), and the
passage from a strict 2-cell to a lax one is an injective functor out of the hom-category of
strict 2-cells (`Cwa.laxInclusion`, `Cwa.TwoCell.toLax_injective`).  The proofs run through the
functoriality of the substituted map of extended contexts (`Cwa.subOver_id`, `Cwa.subOver_comp`,
`Cwa.subOver_subOver`), which is the lax replacement for the composition of the canonical maps
`Cwa.substCompare_comp` used by the strict 2-cells.

`Start/CwaLaxWhisker.lean` adds the horizontal direction: a lax 2-cell is whiskered by a morphism
of models on either side (`Cwa.LaxTwoCell.whiskerLeft`, `Cwa.LaxTwoCell.whiskerRight`), and both
whiskerings are functorial in the 2-cell (`Cwa.LaxTwoCell.whiskerLeft_id`,
`Cwa.LaxTwoCell.whiskerLeft_vcomp`, `Cwa.LaxTwoCell.whiskerRight_id`,
`Cwa.LaxTwoCell.whiskerRight_vcomp`).  Whiskering on the right transports the comparison through
the morphism, which works because a morphism of models carries the substituted map of extended
contexts to the substituted map of the image (`Cwa.morOver_subOver`).

`Start/CwaLaxRigid.lean` then removes what looked like the obstruction to the interchange law.  The
comparison carried by a lax 2-cell is *not* data: it is the map into the pullback prescribed by the
two laws, so a lax 2-cell is determined by its natural transformation (`Cwa.LaxTwoCell.ext_of_nat`)
and every natural transformation of the functors on contexts underlies exactly one
(`Cwa.LaxTwoCell.ofNat`, `Cwa.LaxTwoCell.equivNatTrans`).  The interchange law is therefore the
interchange law for natural transformations (`Cwa.LaxTwoCell.whisker_exchange` in
`Start/CwaLaxInterchange.lean`), for two arbitrary lax 2-cells and not merely when one of them is
strict.

With it, `Start/CwaLaxBicat.lean` assembles the **2-category of models with the lax 2-cells**
(`Cwa.LaxCModel.instBicategory`, strict by `Cwa.LaxCModel.instStrict`), whose 2-cells are exactly
the natural transformations (`Cwa.LaxCModel.homEquivNatTrans`).  `Start/PbCatBicat.lean` gives the
matching 2-category of categories with pullbacks, and `Start/CwaStrictLaxWhisker.lean` proves that
strictification carries whiskering to whiskering (`Cwa.laxTwoCellOfNatTrans_whiskerLeft`,
`Cwa.laxTwoCellOfNatTrans_whiskerRight`), so it is 2-functorial for the lax 2-cells in both
dimensions.  Finally `Start/CwaLaxBiInitial.lean` states bi-initiality in the lax 2-category and
reduces it to a question about the functors on contexts (`Cwa.LaxCModel.biInitial_iff`); the
syntactic model of `λΠ` is not bi-initial there either
(`LambdaPiLaxBiInitial.not_biInitial_laxSyntacticCModel`), for the same reason as in the strict
case, and for the models with injective products the two existence clauses hold while the
uniqueness clause is reduced to the uniqueness of natural transformations and is not claimed.
-/

#check @Cwa.Model.ctx
#check @Cwa.PbCat.toCat
#check @Cwa.strictification_comp_ctx
#check @Cwa.strictification_faithful
#check @Cwa.strictification_reflects_iso
#check @Cwa.twoCell_strict_obj_eq
#check @Cwa.twoCell_strict_nat_app
#check @Cwa.subsingleton_twoCell_strict
#check @Cwa.twoCell_strict_self_nat
#check @Cwa.isEmpty_twoCell_id_coyoneda
#check @Cwa.LaxTwoCell
#check @Cwa.TwoCell.toLax
#check @Cwa.LaxTwoCell.vcomp
#check @Cwa.laxTwoCellOfNatTrans
#check @Cwa.laxTwoCellOfNatTrans_id
#check @Cwa.laxTwoCellOfNatTrans_comp
#check @Cwa.nonempty_laxTwoCell_id_coyoneda
#check @Cwa.subOver_comp
#check @Cwa.subOver_subOver
#check @Cwa.LaxTwoCell.id_vcomp
#check @Cwa.LaxTwoCell.vcomp_id
#check @Cwa.LaxTwoCell.vcomp_assoc
#check @Cwa.laxMorCategory
#check @Cwa.laxInclusion
#check @Cwa.TwoCell.toLax_injective
#check @Cwa.morOver
#check @Cwa.morOver_subOver
#check @Cwa.LaxTwoCell.whiskerLeft
#check @Cwa.LaxTwoCell.whiskerRight
#check @Cwa.LaxTwoCell.whiskerLeft_vcomp
#check @Cwa.LaxTwoCell.whiskerRight_vcomp
#check @Cwa.LaxTwoCell.ext_of_nat
#check @Cwa.LaxTwoCell.ofNat
#check @Cwa.LaxTwoCell.equivNatTrans
#check @Cwa.LaxTwoCell.whisker_exchange
#check @Cwa.PbCat.instBicategory
#check @Cwa.LaxCModel.instBicategory
#check @Cwa.LaxCModel.instStrict
#check @Cwa.LaxCModel.homEquivNatTrans
#check @Cwa.laxTwoCellOfNatTrans_whiskerLeft
#check @Cwa.laxTwoCellOfNatTrans_whiskerRight
#check @Cwa.LaxCModel.biInitial_iff
#check @LambdaPiLaxBiInitial.not_biInitial_laxSyntacticCModel
#check @LambdaPiLaxBiInitial.nonempty_laxTwoCell_modelHom

/-!
### How far strictification is from an equivalence: fullness

`Start/CwaStrictFull.lean` settles the remaining 1-categorical question about the comparison
between models of a dependent type theory and categories with pullbacks: is strictification
*full*?  The answer has two halves.

On the underlying functors it is.  A morphism of models out of a strictified category carries the
extension square of a local universe to a pullback (`Cwa.isPullback_map_extend`), and *every*
pullback square is isomorphic to one of those, because a morphism `p : Y ⟶ Γ` is presented by the
local universe `LuTy.ofHom p`.  Hence the functor on contexts of an arbitrary morphism of
strictified models preserves pullbacks with no hypothesis at all
(`Cwa.Mor.map_isPullback`, `Cwa.Mor.preservesLimitsOfShape_fnc`), so it is already a morphism of
`Cwa.PbCat` (`Cwa.exists_pbCatHom_fnc`).

On types it is not.  What a morphism of models chooses is a *presentation* of a type, and that is
pinned down only up to isomorphism over the base (`Cwa.tyMapCompareIso`,
`Cwa.tyMapCompareIso_hom_disp`).  In the indiscrete category on two objects (`Cwa.Chaotic`) every
hom-set is a singleton, so replacing the total space of every local universe by the other object
of the category is a morphism of models over the identity functor (`Cwa.chaoticSwapMor`) which no
functor induces: `Cwa.not_full_strictification`.

So the honest 1-categorical statement is that strictification is faithful, reflects isomorphisms,
is full on the underlying functors and full up to a canonical isomorphism of presentations — but
not full on the nose.  Any equivalence with locally cartesian closed categories has to be stated
up to isomorphism of types, just as the failure of 2-functoriality in `Start/CwaStrictRigid.lean`
already indicated for the 2-cells.
-/

#check @Cwa.isPullback_map_extend
#check @Cwa.Mor.map_isPullback
#check @Cwa.Mor.preservesLimitsOfShape_fnc
#check @Cwa.exists_pbCatHom_fnc
#check @Cwa.tyMapCompareIso
#check @Cwa.tyMapCompareIso_hom_disp
#check @Cwa.chaoticSwapMor
#check @Cwa.not_full_strictification

/-!
### Realizability: partial combinatory algebras and assemblies

`Start/PCA.lean` defines partial combinatory algebras and proves combinatory completeness:
bracket abstraction turns any applicative expression into an element of the algebra.
`Start/PCATotal.lean` records that every total combinatory algebra — in particular every λ-model
of `Start/LambdaModel.lean` — is one, and `Start/PCAKleene.lean` builds Kleene's first algebra
`K₁`, the natural numbers under Turing application, using the s-m-n theorem.

`Start/KleeneTwoBasic.lean` and `Start/KleeneTwo.lean` build the other pole of the picture,
**Kleene's second algebra `K₂`**: Baire space `ℕ → ℕ` with the application of *function*
realizability, where `α | β` answers queries about finite initial segments of `β`.  The first
module sets up the application (`Realizability.KleeneTwo.appK`), proves Kleene's continuity
principle — a value of `α | β` is produced by a finite initial segment of `β` — and constructs
the *canonical associate* of a continuous operation on Baire space, which yields the combinator
`k`.  The combinator `s` cannot be produced that way, because the operation
`(α, β) ↦ (associate of γ ↦ (α|γ)|(β|γ))` must itself be continuous in `α` and `β`; the second
module builds it from an explicit finite approximation, proves the approximation sound and
complete, and concludes that `K₂` is a partial combinatory algebra
(`Realizability.KleeneTwo.instPCABaire`).  The application is genuinely partial: an element that
never answers applies to nothing.

`Start/PCAMorphism.lean` adds the morphisms of Longley's programme, **applicative morphisms**:
a total relation assigning to each element of `A` a nonempty set of representatives in `B`,
tracked by a single element of `B`.  Every PCA has an identity morphism, realized by `λ x y. x y`
from combinatory completeness, applicative morphisms compose, and there is a morphism `K₁ → K₂`
sending a number to the constant function with that value: number realizability lands inside
function realizability.  Continuity has a Brouwerian consequence: no element of `K₂` decides
whether its argument is the zero function (`Realizability.KleeneTwo.no_zero_test`).

`Start/KleeneNoRetraction.lean` shows that the inclusion cannot be reversed.  Applicative
morphisms `K₂ → K₁` do exist — the trivial one, where every element of the target represents
every element of the source (`Realizability.AppMorphism.trivialMor`) — so the statement has to
ask that the target read something back, and then there is none
(`Realizability.KleeneTwo.no_separatesBits_morphism`): the projections `β ↦ β n` are continuous,
hence are elements of `K₂`, so a representative of a `0/1`-valued `β` together with the realizer
would determine every value of `β`, and a set of naturals would be named by a natural number.

`Start/PCAOrder.lean` turns this into an order.  Ordering the partial combinatory algebras by the
mere existence of an applicative morphism (`Realizability.PCALe`) gives a preorder that is
**degenerate** — the trivial morphism makes every algebra precede every other one, so all of them
are equivalent (`Realizability.pcaEquiv_of_any`).  The informative order is carried by the
morphisms that *decide* their representatives (`Realizability.AppMorphism.Decides`: one element of
the target tells representatives of the combinator `k` from representatives of `k i`); the
identity decides and decidable morphisms compose, so this is again a preorder
(`Realizability.pcaLeD_refl`, `Realizability.pcaLeD_trans`), and in it the two Kleene algebras are
separated: `Realizability.KleeneTwo.kOneToTwo_decides` makes `K₁ ⪯ K₂`, while
`Realizability.KleeneTwo.not_decides` shows no morphism `K₂ → K₁` decides — a decision of the two
combinators already separates bits — whence `Realizability.KleeneTwo.kleene_strict`: `K₁ < K₂`.

`Start/Specker.lean` takes the first step from function realizability into **computable
analysis**.  A *Specker sequence* is a computable, nondecreasing, bounded sequence of rationals
whose limit is not computable, so the monotone convergence theorem fails effectively.  The
sequence `Lambda.speckerVal` adds `2^{-(k+1)}` for every index `k < n` that has entered the
halting set by stage `n`; it is nondecreasing (`Lambda.speckerVal_monotone`), bounded by `1`
(`Lambda.speckerVal_lt_one`) and computable, its numerators over `2^n` being a computable
function of `n` (`Lambda.computable_speckerNum`, `Lambda.speckerVal_eq`).  Yet it has **no
computable modulus of convergence** (`Lambda.specker_no_computable_modulus`): from one, the
halting set of `Start/KleeneK.lean` would be decidable, contradicting the undecidability of `K`.

`Start/SpeckerReal.lean` takes the limit.  `Lambda.speckerReal` is the supremum of the sequence
in `ℝ`, and `Lambda.specker_limit_not_computable` shows that this real number is **not
computable**: no computable `f : ℕ → ℕ` has `|speckerReal - f m / 2 ^ m| < 2 ^ (-m)` for every
`m`.  The proof searches, with `Nat.rfind`, for a stage of the sequence beyond the lower bound
supplied by `f`; the stage found is close enough to the limit that the elements of the halting
set below the precision have all appeared, so the halting set would be decidable.  This is the
classical statement of Specker's theorem: a computable, nondecreasing, bounded sequence of
rationals can converge to a non-computable real.

`Start/ComputableReal.lean` runs the construction of **computable analysis** on top of `K₂`.  A
real number is presented by a *name* — a sequence of coded rationals converging to it with error
at most `2 ^ (-i)` at stage `i` (`Realizability.KleeneTwo.IsName`) — and a function `f : ℝ → ℝ`
is computable when a single element of `K₂` turns every name of `x` into a name of `f x`
(`Realizability.KleeneTwo.Realizes`).  Such a function is **continuous**, with an explicit
modulus (`Realizability.KleeneTwo.Realizes.exists_modulus`,
`Realizability.KleeneTwo.IsComputableFun.continuous`): the finite initial segment of the name of
`x` that the computation of the `k`-th output rational reads is a modulus, because every point
near enough to `x` has a name beginning with that same segment — this is the gluing lemma
`Realizability.KleeneTwo.glue_isName`, and it is where the spare half of a *fast* name is spent.
So the step function is not computable (`Realizability.KleeneTwo.not_isComputableFun_step`)
although each of its values is a computable real, while the identity and the constants are
(`Realizability.KleeneTwo.isComputableFun_id`,
`Realizability.KleeneTwo.isComputableFun_const`).  This is the type-two counterpart of the
Kreisel–Lacombe–Shoenfield theorem, which is the same statement for Markov computability and is
not proved here.

`Start/Assembly.lean` and `Start/AssemblyCcc.lean` build the category of assemblies over an
arbitrary PCA and show it is cartesian closed: sets with realizers, tracked maps as morphisms,
Church pairs as products and tracked function spaces as exponentials.

`Start/AssemblyLimits.lean` adds equalizers, hence all finite limits, and
`Start/AssemblyNNO.lean` a **natural numbers object**: the assembly of natural numbers realized
by the Church numerals satisfies Lawvere's universal property.

`Start/AssemblyColimits.lean` adds the finite colimits: the empty assembly is initial, the
coproduct is the disjoint union with a boolean tag stored alongside the realizer — the copairing
reads the tag, selects one of the two trackers and applies it, so no branch is evaluated
speculatively — and the coequalizer is the quotient of the codomain carrying the realizers of its
representatives.  So `Asm(A)` is finitely complete and finitely cocomplete.

`Start/AssemblySubobject.lean` classifies the sub-assemblies: the assembly of propositions, on
which every element of the algebra realizes everything, receives from each predicate `P` on `X` a
characteristic map, and the sub-assembly cut out by `P` is the pullback of `true` along it — the
unique map with that property.  This is a classifier for the *regular* subobjects, the ones whose
realizers are inherited from the ambient assembly, not for every mono: `Asm(A)` is not a topos.

`Start/AssemblyImage.lean` identifies the monomorphisms with the injections and the epimorphisms
with the surjections, and factors every morphism through its **image**: the set-theoretic image,
where a point is realized by the realizers of its preimages.  That first factor is a *strong*
epimorphism — in a square against a mono the diagonal filler is computed by the tracker of the
top map — so `Asm(A)` has strong epi-mono factorizations and images.  The image is not in general
the sub-assembly of the codomain on the image set: a point of the image is realized only by the
realizers it inherits from its preimages, which is why the classifier above sees only the regular
subobjects.

`Start/AssemblyRegular.lean` identifies those strong epimorphisms computationally: they are the
morphisms that **lift realizers**, i.e. for which a single element of the algebra turns a realizer
of a point of the codomain into a realizer of one of its preimages.  Lifting combinators are
transported along the explicit pullback — the sub-assembly of the product where the two maps
agree — by applying the tracker of the base map, lifting, and pairing with the realizer one
started from.  So strong epimorphisms are stable under pullback and `Asm(A)` is a regular
category.

`Start/AssemblyGlobalSections.lean` relates assemblies to bare sets: forgetting the realizers is
left adjoint to the indiscrete assembly, in which everything realizes everything; the indiscrete
functor is fully faithful, the carrier of an assembly is its set of global sections — the maps out
of the terminal assembly — and the classifier above is the indiscrete assembly on `Prop`.

`Start/AssemblyKleene.lean` specialises all of this to Kleene's first algebra, where a number
realizes itself.  The morphisms of that standard numbers assembly are **exactly the computable
functions** — one direction is the s-m-n theorem, the other reads a tracker as a code — and the
diagonal function `n ↦ φₙ(n) + 1` is not among them, so the global sections functor is not full
and `Asm(K₁)` is not the category of sets.  The function object of that assembly therefore has the
computable functions as its elements and their indices as its realizers, and out of the product of
two copies of it the tracked maps are exactly the computable functions of two arguments, Church
pairing and the two projection combinators being computable.
Iterating a tracked endomorphism is itself partial recursive, so the standard numbers assembly is
a natural numbers object; since a natural numbers object is unique up to isomorphism, it is
isomorphic to the Church numeral one, which is the effective interconversion of numbers and
numerals.

`Start/AssemblyKleeneBool.lean` adds the booleans of `Asm(K₁)`, `true` realized by `1` and `false`
by `0`, and the same analysis of their maps: a boolean-valued function of the numbers is tracked
exactly when it is computable, so a predicate on the numbers has a characteristic morphism into
the booleans exactly when it is a **computable predicate**.  Self-halting is not computable — the
machine that diverges exactly when a putative decision procedure says "halts" refutes it on its
own index — so it has no characteristic boolean map, in either polarity: unlike the object of
propositions above, the booleans of `Asm(K₁)` classify no sub-assembly cut out by an undecidable
predicate — and self-halting *is* recursively enumerable, a predicate being recursively
enumerable exactly when it is the domain of convergence of an element of `K₁`.  The booleans are
nevertheless the coproduct `1 + 1`: the tag of a boolean can be read off
effectively, so the two points `false` and `true` exhibit the booleans as a coproduct of two
copies of the terminal assembly.

`Start/AssemblyProjective.lean` identifies the objects that are projective for those covers.  An
assembly is **partitioned** when each of its points has exactly one realizer; such an assembly is
projective for the morphisms that lift realizers, because a map out of it is lifted by composing
its tracker with the lifting combinator — this is the constructive content of the axiom of choice
in realizability.  Every assembly is covered by a partitioned one, namely by the pairs `(a, x)`
with `a` a realizer of `x`, so `Asm(A)` has enough regular projectives; and conversely a regular
projective is a retract of that cover, hence isomorphic to a partitioned assembly, so the regular
projectives are exactly the assemblies isomorphic to partitioned ones, a class closed under
binary products.  Projectivity for *all*
epimorphisms is strictly stronger and fails already over `K₁`: the standard numbers assembly is
partitioned, hence regular projective, but the identity map onto the indiscrete assembly on the
numbers is an epimorphism that does not lift realizers, and along it the non-computable diagonal
function has no lift.

`Start/AsmExReg.lean` and its satellites begin the **exact completion** of that regular category,
the construction whose result is the effective topos.  An object is an assembly together with a
pseudo-equivalence relation on it, presented computationally: proofs of `x ~ y` carry realizers,
their two endpoints are computable from the proof, and reflexivity, symmetry and transitivity are
each witnessed by an element of the algebra.  A morphism is a function that transports proofs
uniformly, two such being identified when a single element of the algebra turns a realizer of `x`
into a proof that the two values are related.  The assemblies embed by taking equality, and the
embedding is full and faithful; it preserves the terminal object and binary products.  The
completion has finite limits: binary products are the pairs of proofs, and the equalizer of two
maps carries at each endpoint a witness that they agree there — witnesses that are data, not
merely assumptions, which is what makes the endpoints of a proof computable.  Finally every
object is a quotient of an assembly: the assembly of proofs of a relation has two endpoint maps,
and the canonical map from the base is their coequalizer, so it is a regular epimorphism.  Every
morphism factors as an epimorphism, the identity on points, followed by a monomorphism, the
middle object being the base of the source with the relation pulled back along the map.

The completion is moreover a **regular category**.  Its regular epimorphisms are exactly its
*covers*: the morphisms with a computable section up to the relation, a function `g` on points
together with an element of the algebra which, from a realizer of `y`, computes a realizer of
`g y` and a proof that `f (g y)` is related to `y`.  A cover is a regular epimorphism because
the monomorphism of its image factorization is then invertible, while the epimorphism of that
factorization is regular — composed with the canonical cover of the source it *is* the canonical
cover of the image; conversely a regular epimorphism is strong, so the monomorphism of its
factorization is invertible and the cover data can be read off the inverse.  Covers are stable
under base change because the base of an object, with equality, is projective for them: from a
realizer of a point `x` one computes a point over `f x`, which lifts the canonical cover through
the pullback, and a right factor of a cover is a cover.  With the coequalizers of kernel pairs,
which are the images, this makes the completion regular in the sense of
`CategoryTheory.Regular`.

It is **not exact**, and `Start/AsmExRegNotExact.lean` settles that question in the negative for
every algebra with three distinct elements — in particular for Kleene's first algebra.  The
reason is the one regularity left open: a morphism into an object of the completion picks one
point per point of the source *and* computes a realizer of the chosen point from a realizer of
the source point, uniformly, by a single element of the algebra.  The counterexample attaches to
each element `s` of the algebra a pair of "witnesses" `cw s false`, `cw s true` chosen so that
the element `s` itself fails to normalize the pair — a three-point pigeonhole, since application
is single-valued and no element can map three pairwise distinct elements into a single one of
them.  The object `X` has two points `(s, false)`, `(s, true)` per element, both realized by `s`
alone; the object `R` has, over each such pair, one point per witness, realized by the pair of
`s` and an element computing the constant function at that witness.  The two endpoint maps
`p₁, p₂ : R ⟶ X` are jointly monic and carry a diagonal, a swap and a composition, so they are
an internal equivalence relation in the sense of
`Realizability.ExReg.NotExact.IsInternalEquiv` — a notion every kernel pair satisfies
(`Realizability.ExReg.NotExact.isInternalEquiv_of_isKernelPair`).  Yet they are the kernel pair
of no morphism: the test object of the counterexample maps into `X` twice, the two maps are
equalized after any candidate `k` because their difference is covered by the cross points, and a
lift into `R` would have to choose one witness per index `s` and compute a realizer of the chosen
cross point from `s` — at the index `s = t`, with `t` the tracker of the lift, that is exactly
what the blocking property forbids
(`Realizability.ExReg.NotExact.exists_internalEquiv_not_kernelPair`,
`Realizability.ExReg.NotExact.kleene_exReg_not_exact`).  So the completion of the *assemblies*,
with arbitrary assemblies as bases, is regular but not exact; the effective topos is obtained by
restricting the bases to the regular projectives, the partitioned assemblies.

The other half of exactness does hold, and `Start/AsmExRegCoeq.lean` proves it: **every internal
equivalence relation of the completion has a coequalizer.**  The quotient is the base of `E` with
a coarser relation — a proof that `x` and `y` are related is a point `r` of the base of `R` with
a realizer of it and proofs, in `E`, that `f₁ r` is related to `x` and `f₂ r` to `y`.  Its
reflexivity is the diagonal of the relation, its symmetry the swap, and its transitivity the
composition, applied to the object of *composable pairs*: pairs of points of `R` whose middle
endpoints are related, realized by their realizers together with a proof of that relation.  The
map onto the quotient is the identity on points, so it is an epimorphism, and a map out of `E`
that identifies the two legs descends along it — the descent is tracked by chaining the two
proofs of the quotient datum with the homotopy that identifies the legs
(`Realizability.ExReg.Coeq.coeqCoforkIsColimit`,
`Realizability.ExReg.Coeq.hasCoequalizer_of_isInternalEquiv`).  Together with the counterexample
above: the quotient exists, but the relation one recovers from it can be strictly coarser than
the one one started from.

**Restricting the bases to the regular projectives repairs exactness.**  The regular projectives
of `Asm(A)` are exactly the assemblies isomorphic to partitioned ones, where a point has exactly
one realizer (`Realizability.Assembly.regularProjective_iff`), and
`Start/AsmExRegProj.lean` and `Start/AsmExRegEffective.lean` prove that on the full subcategory
`Realizability.ExReg.ExRegP` of the objects whose base is partitioned **every internal
equivalence relation is effective**: the map onto the quotient above is its coequalizer and it is
that map's kernel pair (`Realizability.ExReg.ExRegP.exists_effective_quotient`,
`Realizability.ExReg.ExRegP.isKernelPair_of_isInternalEquiv`).  Two ingredients make it work,
both supplied by probes — objects whose points *are* their realizers, so that a tracker out of
them may read the data the points carry (`Realizability.ExReg.pairERel`,
`Realizability.ExReg.partitioned_pairERel`, `Realizability.ExReg.homotopic_pair`).  The first is
joint monicity read computationally: probing the relation with the tuples consisting of two
points of `R`, realizers of them and proofs that their images agree turns joint monicity into a
single element of the algebra that manufactures the proof relating the two points
(`Realizability.ExReg.JMTracker`, `Realizability.ExReg.jmTracker_of_jointlyMono`).  The second is
that the composable pairs can be probed as well, so that the transitivity of the quotient
relation only needs composites of maps out of *projective* objects, which is all that the
subcategory supplies (`Realizability.ExReg.compData`, `Realizability.ExReg.EqvDataP`).  With
them the lifting goes through: two maps out of an object with partitioned base which agree in the
quotient factor through the relation, because the single realizer of a point of the source
determines the point of `R` to be chosen and a realizer of it
(`Realizability.ExReg.exists_liftPre`, `Realizability.ExReg.existsUnique_lift`) — exactly what
the counterexample shows to be impossible over an arbitrary base.  What remains open for that
subcategory is its regularity as a category in its own right (closure of the finite limits and
the image factorizations under the restriction), its universal property among exact categories,
its topos structure, and its identification with the effective topos.
-/

#check @Realizability.PCA
#check @Realizability.PCA.lam_app
#check @Realizability.PCA.lam_lam_app
#check @Realizability.PCA.pairComb_app
#check @Realizability.TCA.toPCA
#check @Realizability.Lambda.lambdaModelPCA
#check @Realizability.Kleene.instPCANat
#check @Realizability.Kleene.k1_app
#check @Realizability.KleeneTwo.appK
#check @Realizability.KleeneTwo.appK_continuous
#check @Realizability.KleeneTwo.appK_zero_eq_none
#check @Realizability.KleeneTwo.instPCABaire
#check @Realizability.KleeneTwo.k2_k_app
#check @Realizability.KleeneTwo.k2_s_dom
#check @Realizability.KleeneTwo.k2_s_app
#check @Realizability.AppMorphism
#check @Realizability.AppMorphism.id
#check @Realizability.AppMorphism.comp
#check @Realizability.KleeneTwo.no_zero_test
#check @Realizability.KleeneTwo.kOneToTwo
#check @Realizability.KleeneTwo.evalAssoc_app
#check @Realizability.AppMorphism.trivialMor
#check @Realizability.KleeneTwo.projAssoc
#check @Realizability.KleeneTwo.appK_projAssoc
#check @Realizability.KleeneTwo.no_separatesBits_morphism
#check @Realizability.pcaLe_trans
#check @Realizability.pcaEquiv_of_any
#check @Realizability.pcaLeD_trans
#check @Realizability.KleeneTwo.kOneToTwo_decides
#check @Realizability.KleeneTwo.not_decides
#check @Realizability.KleeneTwo.kleene_strict
#check @Realizability.KleeneTwo.no_readsNumerals_morphism
#check @Lambda.speckerVal
#check @Lambda.speckerVal_monotone
#check @Lambda.speckerVal_lt_one
#check @Lambda.computable_speckerNum
#check @Lambda.specker_no_computable_modulus
#check @Lambda.speckerReal
#check @Lambda.speckerVal_le_speckerReal
#check @Lambda.speckerReal_le_one
#check @Lambda.specker_limit_not_computable
#check @Realizability.KleeneTwo.IsName
#check @Realizability.KleeneTwo.Realizes
#check @Realizability.KleeneTwo.IsComputableFun
#check @Realizability.KleeneTwo.Realizes.exists_modulus
#check @Realizability.KleeneTwo.IsComputableFun.continuous
#check @Realizability.KleeneTwo.not_isComputableFun_step
#check @Realizability.KleeneTwo.isComputableFun_id
#check @Realizability.Assembly
#check @Realizability.Assembly.instCategory
#check @Realizability.Assembly.isTerminalUnitAsm
#check @Realizability.Assembly.prodFanIsLimit
#check @Realizability.Assembly.curryEquiv
#check @Realizability.Assembly.instClosed
#check @Realizability.Assembly.monoidalClosed
#check @Realizability.Assembly.eqForkIsLimit
#check @Realizability.Assembly.instHasFiniteLimits
#check @Realizability.Assembly.isInitialEmptyAsm
#check @Realizability.Assembly.coprodCofanIsColimit
#check @Realizability.Assembly.coeqCoforkIsColimit
#check @Realizability.Assembly.instHasFiniteColimits
#check @Realizability.Assembly.isNNO_natAsm
#check @Realizability.Assembly.propAsm
#check @Realizability.Assembly.homPropEquiv
#check @Realizability.Assembly.isPullback_subAsm
#check @Realizability.Assembly.mono_iff_injective
#check @Realizability.Assembly.epi_iff_surjective
#check @Realizability.Assembly.strongEpi_imageFactor
#check @Realizability.Assembly.instHasImages
#check @Realizability.Assembly.strongEpi_iff_liftsRealizers
#check @Realizability.Assembly.isPullback_pbAsm
#check @Realizability.Assembly.strongEpi_of_isPullback
#check @Realizability.Assembly.exists_unique_charMap
#check @Realizability.Assembly.gammaNablaAdj
#check @Realizability.Assembly.nablaFullyFaithful
#check @Realizability.Assembly.gammaFunctor_faithful
#check @Realizability.Assembly.gammaFunctor_essSurj
#check @Realizability.Assembly.globalSectionsEquiv
#check @Realizability.Kleene.natK1
#check @Realizability.Kleene.tracked_natK1_iff
#check @Realizability.Kleene.natK1EndEquiv
#check @Realizability.Kleene.exists_not_tracked_natK1
#check @Realizability.Kleene.not_full_gammaFunctor
#check @Realizability.Kleene.tracked_prod_natK1_iff
#check @Realizability.Kleene.realizes_expAsm_natK1
#check @Realizability.Kleene.expAsmNatK1Equiv
#check @Realizability.Kleene.isNNO_natK1
#check @Realizability.Kleene.natK1IsoNatAsm
#check @Realizability.Kleene.boolK1
#check @Realizability.Kleene.tracked_boolK1_iff
#check @Realizability.Kleene.boolHomEquiv
#check @Realizability.Kleene.exists_charBool_iff
#check @Realizability.Kleene.not_computable_selfHalt
#check @Realizability.Kleene.no_charBool_selfHalt
#check @Realizability.Kleene.boolK1_not_classifier
#check @Realizability.Kleene.rePred_iff_exists_index
#check @Realizability.Kleene.not_computablePred_selfHalt
#check @Realizability.Kleene.boolK1IsoCoprod
#check @Realizability.Kleene.boolCofanIsColimit
#check @Realizability.Assembly.Partitioned
#check @Realizability.Assembly.Partitioned.regularProjective
#check @Realizability.Assembly.exists_partitioned_cover
#check @Realizability.Assembly.regularProjective_iff
#check @Realizability.Assembly.RegularProjective.prod
#check @Realizability.Kleene.regularProjective_natK1
#check @Realizability.Kleene.not_projective_natK1
#check @Realizability.Kleene.not_liftsRealizers_natToNabla
#check @CategoryTheory.Limits.IsNNO.iso
#check @CategoryTheory.Limits.IsNNO.of_iso
#check @Realizability.ExReg.ERel
#check @Realizability.ExReg.instCategory
#check @Realizability.ExReg.instFullEmb
#check @Realizability.ExReg.instFaithfulEmb
#check @Realizability.ExReg.isTerminalTerm
#check @Realizability.ExReg.epi_quot
#check @Realizability.ExReg.prodFanIsLimit
#check @Realizability.ExReg.embProdIso
#check @Realizability.ExReg.embTermIso
#check @Realizability.ExReg.eqForkIsLimit
#check @Realizability.ExReg.instHasFiniteLimits
#check @Realizability.ExReg.quotIsColimit
#check @Realizability.ExReg.regularEpi_quot
#check @Realizability.ExReg.imgFac_comp_imgIncl
#check @Realizability.ExReg.epi_imgFac
#check @Realizability.ExReg.mono_imgIncl
#check @Realizability.ExReg.cover_iff_isRegularEpi
#check @Realizability.ExReg.regularEpi_imgFac
#check @Realizability.ExReg.isIso_imgIncl_of_cover
#check @Realizability.ExReg.cover_of_isPullback
#check @Realizability.ExReg.hasCoequalizer_of_isKernelPair
#check @Realizability.ExReg.instRegular
#check @Realizability.ExReg.NotExact.IsInternalEquiv
#check @Realizability.ExReg.NotExact.isInternalEquiv_of_isKernelPair
#check @Realizability.ExReg.NotExact.exists_internalEquiv_not_kernelPair
#check @Realizability.ExReg.NotExact.kleene_exReg_not_exact
#check @Realizability.ExReg.Coeq.EqvData
#check @Realizability.ExReg.Coeq.eqvData_of_isInternalEquiv
#check @Realizability.ExReg.Coeq.compERel
#check @Realizability.ExReg.Coeq.coeqObj
#check @Realizability.ExReg.Coeq.coeqCoforkIsColimit
#check @Realizability.ExReg.Coeq.hasCoequalizer_of_isInternalEquiv
#check @Realizability.ExReg.ProjBase
#check @Realizability.ExReg.ExRegP
#check @Realizability.ExReg.pairERel
#check @Realizability.ExReg.partitioned_pairERel
#check @Realizability.ExReg.homotopic_pair
#check @Realizability.ExReg.JMTracker
#check @Realizability.ExReg.jmTracker_of_jointlyMono
#check @Realizability.ExReg.compData
#check @Realizability.ExReg.EqvDataP
#check @Realizability.ExReg.eqvDataP_of_isInternalEquiv
#check @Realizability.ExReg.coeqObjP
#check @Realizability.ExReg.exists_liftPre
#check @Realizability.ExReg.existsUnique_lift
#check @Realizability.ExReg.ExRegP.regularProjective_base
#check @Realizability.ExReg.ExRegP.exists_effective_quotient
#check @Realizability.ExReg.ExRegP.isKernelPair_of_isInternalEquiv


/-! `Start/AsmExRegProjStructure.lean` (`M17-EXREG-PROJ-REGULAR`, partial): categorical structure
on the full subcategory `ExRegP` of partitioned bases: a terminal object (`unitP`,
`unitP_isTerminal`, `hasTerminalExRegP`), binary and finite products (`prodP`,
`prodPFanIsLimit`, `hasBinaryProductsExRegP`, `hasFiniteProductsExRegP`), and the image
factorization `imgFacP' f ≫ imgInclP' f = f` with an epimorphism and a monomorphism.  Equalizers,
regularity in its own right and the universal property are still open. -/

#check @Realizability.ExReg.unitP_isTerminal
#check @Realizability.ExReg.prodPFanIsLimit
#check @Realizability.ExReg.imgFacP'_comp_imgInclP'
#check @Realizability.ExReg.imgFacP'_epi
#check @Realizability.ExReg.imgInclP'_mono

/-!
### PERs, modest sets and the PER model of System F

`Start/PER.lean` defines partial equivalence relations over a PCA, their function space and the
intersection of an *arbitrary* family — the ingredient impredicative quantification needs.
`Start/Modest.lean` shows the cartesian closed structure of `Asm(A)` restricts to modest
assemblies, the assemblies presented by PERs.

`Start/ModestEquiv.lean` turns that dictionary into an equivalence of categories: PERs with the
tracked maps of their quotients are the same thing as the modest assemblies, and under the
equivalence the arrow PER is the exponential of the two assemblies.  `Start/ModestCcc.lean` draws
the categorical consequence: the modest assemblies, hence the PERs, form a cartesian closed
category in their own right.  `Start/ModestColimits.lean` completes that with the remaining
finite (co)limits: sub-assemblies and quotients of modest assemblies are modest, and so are
coproducts as soon as the algebra has more than one element — which is exactly when its two
boolean tags are distinguishable — so the modest assemblies, hence the PERs, are finitely
complete and finitely cocomplete.

`Start/ModestImage.lean` restricts the regular structure of `Asm(A)` to the subcategory: the image
of a modest assembly is modest, because a realizer of a point of the image realizes a preimage of
it and modesty of the domain determines that preimage.  Since the subcategory is full, the
diagonal fillers and the pullbacks of `Asm(A)` stay inside it, so the modest assemblies — hence
the PERs — have images and are a regular category, with the same computational description of the
strong epimorphisms.

`Start/ModestReflect.lean` goes back the other way: identifying the elements of an assembly that
share a realizer makes it modest, universally so, because a morphism into a modest assembly cannot
separate two such elements — its tracker computes a single value on the common realizer.  The
quotient is therefore left adjoint to the inclusion, and the modest assemblies, equivalently the
PERs, are a **reflective** subcategory of the assemblies.

`Start/ModestNNO.lean` adds the last piece of first-order structure: the assembly of natural
numbers of `Start/AssemblyNNO.lean` is itself modest once the algebra has more than one element.
A realizer of `n` must send the tagging combinator `λx. pair k x` and the base point `k` to the
tower of `n` nested pairs over `k`, and those towers are pairwise distinct, so no element can
realize two different numbers.  The modest assemblies therefore have a natural numbers object,
the same one as `Asm(A)`.  `Start/PERNNO.lean` carries it over to the partial equivalence
relations, through the general observation that an equivalence of categories preserves natural
numbers objects: a recursion datum is pulled back along the counit isomorphism, solved on the
other side, and pushed forward again.

`Start/PERSystemF.lean` is the payoff: over any λ-model, System F types are interpreted by PERs,
`∀` by the intersection over all PERs, and every typable term is related to itself — a semantic
model of System F, independent of the reducibility-candidate argument of `Start/SystemF.lean`.
-/

#check @Realizability.PER
#check @Realizability.PER.arrow
#check @Realizability.PER.iInter
#check @Realizability.PER.modest_toAsm
#check @Realizability.Assembly.modest_unitAsm
#check @Realizability.Assembly.Modest.prod
#check @Realizability.Assembly.Modest.exp
#check @Realizability.Assembly.toPER
#check @Realizability.PER.tracked_iff
#check @Realizability.Assembly.toPERIso
#check @Realizability.PER.toModestFullyFaithful
#check @Realizability.perEquivModest
#check @Realizability.PER.arrowIso
#check @Realizability.Assembly.Modest.of_iso
#check @Realizability.Modest.instMonoidalClosed
#check @Realizability.PER.instMonoidalClosed
#check @Realizability.PER.toModestArrowIso
#check @Realizability.PCA.k_ne_kI
#check @Realizability.Assembly.Modest.coprod
#check @Realizability.Assembly.Modest.coeq
#check @Realizability.Modest.instHasFiniteLimits
#check @Realizability.Modest.instHasFiniteColimits
#check @Realizability.PER.instHasFiniteLimits
#check @Realizability.PER.instHasFiniteColimits
#check @Realizability.Assembly.Modest.image
#check @Realizability.Modest.instHasImages
#check @Realizability.Modest.strongEpi_iff_liftsRealizers
#check @Realizability.Modest.strongEpi_of_isPullback
#check @Realizability.Assembly.modest_modestQuot
#check @Realizability.Assembly.modestLift_uniq
#check @Realizability.Modest.reflectorAdj
#check @Realizability.Modest.instReflective
#check @Realizability.PER.reflectorAdj
#check @Realizability.PCA.k_ne_pairEl_k
#check @Realizability.Assembly.modest_natAsm
#check @Realizability.Modest.isNNO_natModest
#check @CategoryTheory.Limits.IsNNO.ofEquivalence
#check @Realizability.PER.isNNO_natPER
#check @SystemF.Per.tyPer
#check @SystemF.Per.tyPer_tyInst
#check @SystemF.Per.sound
#check @SystemF.Per.dom_interp_of_typing
#check @SystemF.Per.dom_interp_idTy
#check @LambdaPi.EtaPar
#check @LambdaPi.betaEtaRed_iff
#check @LambdaPi.Typing.betaEta_sn
#check @LambdaPi.Typing.hasBetaEtaNormalForm
#check @LambdaPi.erased_step_eta_comm
#check @LambdaPi.erased_betaEta_church_rosser
#check @LambdaPi.betaEtaConv_eraseAnn
#check @LambdaPi.betaEtaConv_iff_join
#check @LambdaPi.betaEtaConv_sort_inj
#check @LambdaPi.not_betaEtaConv_sort_pi
#check @LambdaPi.betaEtaConv_pi_inv
#check @Rewriting.Star
#check @Rewriting.Conv
#check @Rewriting.confluent_of_diamond
#check @Rewriting.conv_iff_joins_of_confluent
#check @Rewriting.commute_of_stronglyCommute
#check @Rewriting.confluent_alt_of_commute
#check @Rewriting.postpones_of_par
#check @Rewriting.star_alt_iff_of_postpones
#check @Rewriting.terminating_of_measure
#check @Rewriting.sn_alt_of_postponesPlus
#check @Rewriting.confluent_of_newman
#check @LuTy.homOverEquivTm
#check @LcccPullbacks.ofNaturalPiStruct
#check @Cwa.nonempty_naturalPiStruct_ofPullbacks_iff

/-! ## The 2-categorical semantics of the dependent product

`Start/CwaLaxNotUnique.lean` settles the uniqueness clause of lax bi-initiality in the negative,
by a model of λΠ on pointed sets, and `Start/LcccPseudofunctor.lean` carries strictification
across to the 2-category of locally cartesian closed categories.

`Start/CwaDemocratic.lean` and `Start/CwaLcccOfFull.lean` describe the models so compared by
properties rather than by construction: a *full* model presents every morphism of contexts as a
display map, its category of contexts has pullbacks, and — the second half, proved here — that
category is locally cartesian closed as soon as the model carries a natural Π-structure whose
substitution on extended contexts is coherent (`LcccPullbacks.ofIsFull`).  The generic bijection
between the maps into a display map lying over a substitution and the terms of the substituted
type is `Start/CwaHomOver.lean`.

`Start/CwaStrictifyFull.lean` compares a full model with the strictification of its own category
of contexts: there is a morphism of models `Cwa.fullStrictify` out of the strictification, the
identity on contexts, bijective on terms, and every type of the model is in its image up to an
isomorphism of extended contexts over the base; for a full *democratic* model with dependent
products the strictification of its contexts is again a model with dependent products
(`Cwa.nonempty_naturalPiStruct_ofPullbacks_of_isFull`).

Whether that comparison is an *equivalence* is settled by `Start/CwaStrictifyEquiv.lean` and
`Start/CwaFamiliesNoStrictify.lean`.  In the lax 2-category a 2-cell is exactly a natural
transformation of the functors on contexts, so an isomorphism of 1-cells is an isomorphism of
those functors (`Cwa.laxIsoOfNatIso`): all that an equivalence needs is a morphism of models back,
and one that is the identity on contexts suffices (`Cwa.fullStrictify_comp_iso_id`,
`Cwa.comp_fullStrictify_iso_id`).  Such a morphism is a universe naming every type, and a full
democratic model need not have one: the standard model of families
(`CwaType.isFull_families`, `CwaType.isDemocratic_families`) admits **no** morphism to the
strictification of its contexts whose functor on contexts is an equivalence
(`CwaType.false_of_mor_isEquivalence`), because every type of `Type u` would then embed into a
single one; so it is **not** equivalent to that strictification
(`CwaType.not_equivalent_ofPullbacks`).
-/

#check @PointedModel.not_subsingleton_laxTwoCell_modelHom
#check @Cwa.lcccPseudofunctor
#check @Cwa.lcccNaturalPiStruct
#check @Cwa.nonempty_naturalPiStruct_toLaxCModel_iff
#check @Cwa.lcccPseudofunctor_map₂_bijective
#check @Cwa.lcccStrictification
#check @Cwa.lcccCtx
#check @Cwa.lcccCtx_map_lcccStrictification_map
#check @Cwa.lcccStrictificationMapCtxMapIso
#check @Cwa.lcccModelCat_biequivalent
#check @Cwa.IsFull
#check @Cwa.IsDemocratic
#check @Cwa.hasPullbacks_of_isFull
#check @Cwa.isFull_ofPullbacks
#check @Cwa.isDemocratic_ofPullbacks
#check @Cwa.homOverEquivTm
#check @Cwa.LcccOfFull.transpose
#check @Cwa.LcccOfFull.transpose_naturality
#check @LcccPullbacks.ofIsFull
#check @Cwa.fullStrictify
#check @Cwa.fullStrictify_tmMap_bijective
#check @Cwa.fullStrictify_essSurj
#check @Cwa.nonempty_naturalPiStruct_ofPullbacks_of_isFull
#check @Cwa.laxIsoOfNatIso
#check @Cwa.fullStrictify_comp_iso_id
#check @Cwa.comp_fullStrictify_iso_id
#check @CwaType.isFull_families
#check @CwaType.isDemocratic_families
#check @CwaType.extCoherent_families
#check @CwaType.false_of_mor_isEquivalence
#check @CwaType.not_equivalent_ofPullbacks

/-!
## Space-bounded computation and Savitch's theorem

Time in this library is Cobham's class, where composition is a constructor; space has to be a
machine, because a space bound is a statement about storage and not about the length of the
computation.  `Start/SpaceMachine.lean` gives the standard model for sublinear space — a
read-only input tape whose head is clamped to the input and its end marker, one binary work tape
whose used length is what the bound constrains, and a transition function returning the *list* of
available instructions, so that determinism (`Complexity.Space.Machine.Deterministic`) is a
property and not a separate model.  On top of it sit `Complexity.Space.DSPACE`,
`Complexity.Space.NSPACE`, `Complexity.Space.LOGSPACE`, `Complexity.Space.PSPACE` and
`Complexity.Space.NPSPACE`, with the inclusions one expects
(`Complexity.Space.nspace_of_dspace`, `Complexity.Space.pspace_of_logspace`) and a machine that
witnesses non-vacuity (`Complexity.Space.dspace_const_decidable`).

`Start/SpaceConfigCount.lean` counts the configurations: a machine running in space `s` on an
input of length `n` has at most `q · (n+1) · (s+1)² · 2 ^ s` of them
(`Complexity.Space.card_boundedCfg_le`), they form a finite graph under the one-step relation,
and acceptance is reachability in that graph
(`Complexity.Space.accepts_iff_exists_reachable_accepting`), so an accepting run can always be
taken shorter than the number of configurations
(`Complexity.Space.exists_short_accepting_run`).

`Start/SavitchReach.lean` is the graph-theoretic core: reachability within `2 ^ (k+1)` steps is
the existence of a midpoint reachable within `2 ^ k` from one side and reaching the target within
`2 ^ k` from the other (`Complexity.Reach.reachLe_succ_iff`); a walk in a finite graph shortens to
one of length below the number of vertices (`Complexity.Reach.exists_steps_lt_card`); so the
midpoint recursion of depth `k` decides reachability as soon as `2 ^ k` is at least the number of
vertices (`Complexity.Reach.reachB_iff_exists_steps`).

Savitch's theorem is the claim that this recursion can be *executed* in small memory, which is a
statement about an implementation, so `Start/SavitchVM.lean` gives one: a deterministic stack
machine whose activation records hold the two endpoints of a subproblem, its depth, an index into
an enumeration of the vertices and one bit.  It returns the value of the recursion and never
holds more than `k` records (`Complexity.Savitch.trace_call`), hence runs in
`(k + 1) · (2 w + 2 d + 1)` bits (`Complexity.Savitch.memBits_le_of_visited`).  Instantiated at
the configuration graph, `Start/SavitchSpace.lean` gives the theorem: the decision
`Complexity.Space.savitchDecide` is correct (`Complexity.Space.savitch_accepts_iff`), each of its
queries is run by the stack machine (`Complexity.Space.savitch_trace`) within
`(k + 1) · (4 k + 3)` bits (`Complexity.Space.savitch_memBits_le`), and
`k ≤ log₂ q + log₂ (n+1) + 2 log₂ (s+1) + s` (`Complexity.Space.savitchDepth_le`) — Savitch's
`O(s²)`.  For a language in `NPSPACE` the memory of the simulation is therefore polynomially
bounded (`Complexity.Space.savitch_poly_memory`).

The honest boundary: the deterministic simulation is exhibited on the stack machine and its
memory is counted in bits of activation records; compiling that machine into an offline Turing
machine of `Start/SpaceMachine.lean` — the routine half of the model-independence of space — is
not formalized, so `NPSPACE = PSPACE` is not claimed as a theorem about
`Complexity.Space.DSPACE`.
-/

#check @Complexity.Space.Machine.SpaceBounded
#check @Complexity.Space.nspace_of_dspace
#check @Complexity.Space.npspace_of_pspace
#check @Complexity.Space.pspace_of_logspace
#check @Complexity.Space.dspace_const_decidable
#check @Complexity.Space.card_boundedCfg_le
#check @Complexity.Space.accepts_iff_exists_reachable_accepting
#check @Complexity.Space.exists_short_accepting_run
#check @Complexity.Reach.reachLe_succ_iff
#check @Complexity.Reach.exists_steps_lt_card
#check @Complexity.Reach.reachB_iff
#check @Complexity.Reach.reachB_iff_exists_steps
#check @Complexity.Savitch.reachL_eq_reachB
#check @Complexity.Savitch.trace_call
#check @Complexity.Savitch.memBits_le_of_visited
#check @Complexity.Space.savitchDepth_le
#check @Complexity.Space.savitch_accepts_iff
#check @Complexity.Space.savitch_trace
#check @Complexity.Space.savitch_memBits_le
#check @Complexity.Space.savitch_poly_memory

/-!
## Quantified Boolean formulas, and the easy half of their PSPACE-completeness

`Start/Qbf.lean` defines quantified Boolean formulas (`Complexity.Qbf.QBF`), their value under an
assignment (`Complexity.Qbf.QBF.eval`), and the true closed ones (`Complexity.Qbf.TQBF`), which is
well defined because the value of a closed formula does not depend on the assignment
(`Complexity.Qbf.QBF.eval_closed`).

The evaluator is again a deterministic stack machine (`Complexity.Qbf.step`), and the theorem
about it is the shape of its memory: started on a formula it returns the formula's value, hands
back the assignment it was given — each quantifier restores the bit it overwrote — and never holds
more than `height p` activation records (`Complexity.Qbf.trace_eval`).  Counting one bit per
variable for the assignment, a pointer and a variable index per record
(`Complexity.Qbf.memBits`), deciding a closed formula costs at most
`varBound p + (height p + 1) · (2 w + 2)` bits (`Complexity.Qbf.tqbf_memBits_le`), which is
quadratic in the size of the formula (`Complexity.Qbf.tqbf_memBits_le_size`): the easy half of the
PSPACE-completeness of `TQBF`.  The hard half — a generic reduction from a space-bounded machine
to a quantified Boolean formula — is not formalized.
-/

#check @Complexity.Qbf.QBF.eval
#check @Complexity.Qbf.QBF.eval_congr
#check @Complexity.Qbf.QBF.eval_closed
#check @Complexity.Qbf.TQBF
#check @Complexity.Qbf.trace_eval
#check @Complexity.Qbf.tqbf_trace
#check @Complexity.Qbf.tqbf_memBits_le
#check @Complexity.Qbf.tqbf_memBits_le_size

/-!
## Bounded reachability as a quantified Boolean formula

`Start/QbfReach.lean` writes the midpoint recursion of `Start/SavitchReach.lean` as a formula.
Vertices are words of `m` bits held in *blocks* of variables (`Complexity.Qbf.blockVal`), and the
edge relation enters as a family of formulas `stepF a b`, one per pair of blocks.  The formula
`Complexity.Qbf.QBF.reachF stepF m k a b t` quantifies over a midpoint and then, universally over
a pair of endpoints, makes a *single* recursive call stand for both legs, so that it grows by one
block of quantifiers per level rather than doubling.

It is correct — it holds exactly when the word in block `a` reaches the word in block `b` within
`2 ^ k` steps, in the sense of `Complexity.Reach.reachLe`
(`Complexity.Qbf.QBF.eval_reachF`) — and small: its size is bounded by the size of one step
formula plus `k * (43 * m + 21) + 10 * m + 5` (`Complexity.Qbf.QBF.size_reachF_le`), so it is
polynomial in the width of a vertex and the depth of the recursion.

This is the formula half of the PSPACE-hardness of `TQBF`.  What is still missing for the
hardness theorem itself is the machine half: that the configuration graph of a space-bounded
machine of `Start/SpaceMachine.lean` admits such a family of step formulas, computed from the
input in polynomial time.
-/

#check @Complexity.Qbf.blockVal
#check @Complexity.Qbf.QBF.reachF
#check @Complexity.Qbf.QBF.eval_reachF
#check @Complexity.Qbf.QBF.size_reachF_le

/-!
## From a space-bounded machine to a quantified Boolean formula

`Start/SpacePadded.lean` normalises a configuration to a fixed width: for a machine running in
space `s`, `Complexity.Space.pad` pads the work tape to `s` cells, `Complexity.Space.Fits`
recognises the configurations of that width inside the bound, and `Complexity.Space.padStep` is
the one-step relation between them.  Padding is a bisimulation, so acceptance is reachability in
the padded graph within `2 ^ savitchDepth` steps
(`Complexity.Space.accepts_iff_reachLe_padStep`).

`Start/QbfCfgWord.lean` writes such a configuration as a word of
`Complexity.Qbf.cfgWidth M x s = q + (n + 1) + 2 s` bits — control state and the two head
positions in unary, the work tape bit by bit.  The encoding is injective on configurations of
that width (`Complexity.Qbf.cfgWord_injective`), so bounded reachability of words is bounded
reachability of configurations (`Complexity.Qbf.reachLe_wordStep_iff`).

`Start/QbfMachine.lean` supplies the step formula that `Start/QbfReach.lean` asks for.  It is a
disjunction over the situations of the machine — a control state, a position of each head and the
bit read — of the constraints one instruction imposes on two blocks; unary heads keep every
constraint a literal or a copy, so one situation costs `O(width)`
(`Complexity.Qbf.QBF.size_stepF_le`) and the formula expresses exactly one step of the machine
(`Complexity.Qbf.QBF.eval_stepF`).  The cases run over the instructions a situation can possibly
offer (`Complexity.Qbf.QBF.allInstr`) rather than over the transition function's own list, so the
size bound holds for every machine, deterministic or not.  Feeding it to the midpoint recursion
gives the *closed* formula `Complexity.Qbf.QBF.machineF M x s`, true exactly when the machine
accepts the input (`Complexity.Qbf.QBF.eval_machineF`), of size polynomial in the number of
states, the length of the input, the space bound and the branching of the transition function
(`Complexity.Qbf.QBF.size_machineF_le`).

`Start/QbfClosed.lean` tracks the free variables of every piece of the construction and concludes
that the formula is *closed* (`Complexity.Qbf.QBF.closed_machineF`), so it is an instance of
`Complexity.Qbf.TQBF`, true exactly when the machine accepts the input
(`Complexity.Qbf.QBF.tqbf_machineF_iff`).  Reading that off for a whole class,
`Start/QbfPspace.lean` gives: **every language in `NPSPACE` — hence every language in `PSPACE` —
has a family of closed quantified Boolean formulas of polynomial size, one per input, true exactly
on the members of the language** (`Complexity.Qbf.QBF.npspace_polySize_tqbf`,
`Complexity.Qbf.QBF.pspace_polySize_tqbf`).

The honest boundary: the map from an input to its formula is not shown here to be computable in
polynomial time, so this is a polynomial-size reduction of membership to `TQBF`, and not yet the
`PSPACE`-hardness of `TQBF`.
-/

#check @Complexity.Space.accepts_iff_reachLe_padStep
#check @Complexity.Qbf.cfgWord
#check @Complexity.Qbf.reachLe_wordStep_iff
#check @Complexity.Qbf.QBF.stepF
#check @Complexity.Qbf.QBF.eval_stepF
#check @Complexity.Qbf.QBF.size_stepF_le
#check @Complexity.Qbf.QBF.machineF
#check @Complexity.Qbf.QBF.eval_machineF
#check @Complexity.Qbf.QBF.size_machineF_le
#check @Complexity.Qbf.QBF.closed_machineF
#check @Complexity.Qbf.QBF.tqbf_machineF_iff
#check @Complexity.Qbf.QBF.npspace_polySize_tqbf
#check @Complexity.Qbf.QBF.pspace_polySize_tqbf

/-!
### `TQBF` as a language of words, and the reduction as a map of words

The classes of `Start/SpaceMachine.lean` are classes of *languages* — sets of binary words — so
stating the hardness of `TQBF` first needs the formulas themselves written down as words.
`Start/QbfWord.lean` gives a self-delimiting binary code: three tag bits per node (two for a
variable or a negation), variable indices in unary (`Complexity.Qbf.QBF.enc`).  A decoder driven
by a fuel bound reads a formula back off the front of a word
(`Complexity.Qbf.QBF.dec_enc_append`), so the code is injective
(`Complexity.Qbf.QBF.enc_injective`), and the code of a formula of size `n` with variables below
`v` is at most `n * (v + 3)` bits long (`Complexity.Qbf.QBF.length_enc_le`).  The codes of the
true closed formulas form the language `Complexity.Qbf.tqbfLang`
(`Complexity.Qbf.tqbfLang_enc_iff`).

`Start/QbfVarBound.lean` bounds every variable of the reduction formula by
`(3 k + 5) * cfgWidth M x s` (`Complexity.Qbf.QBF.varBound_machineF_le`), which together with the
size bound of `Start/QbfPspace.lean` bounds the *length of its code*
(`Complexity.Qbf.QBF.length_enc_machineF_le`) by a polynomial in the input length
(`Complexity.Qbf.QBF.polyBound_wordBound`).  Hence: **every language in `NPSPACE`, and so every
language in `PSPACE`, is mapped into `tqbfLang` by one map of words whose output length is bounded
by a single polynomial in the input length** (`Complexity.Qbf.QBF.npspace_polyLength_tqbfWord`,
`Complexity.Qbf.QBF.pspace_polyLength_tqbfWord`).

The honest boundary is now the only thing between this and the `PSPACE`-hardness of `TQBF`: that
map of words is not shown to be computable in polynomial time, i.e. to be the value of a term of
`Complexity.Cob`.
-/

#check @Complexity.Qbf.QBF.enc
#check @Complexity.Qbf.QBF.dec_enc_append
#check @Complexity.Qbf.QBF.enc_injective
#check @Complexity.Qbf.QBF.length_enc_le
#check @Complexity.Qbf.tqbfLang
#check @Complexity.Qbf.tqbfLang_enc_iff
#check @Complexity.Qbf.QBF.varBound_machineF_le
#check @Complexity.Qbf.QBF.length_enc_machineF_le
#check @Complexity.Qbf.QBF.polyBound_wordBound
#check @Complexity.Qbf.QBF.npspace_polyLength_tqbfWord
#check @Complexity.Qbf.QBF.pspace_polyLength_tqbfWord

/-!
### The code of the reduction formula as a stream of blocks

What a polynomial-time reduction would have to *write* is the word of the previous section, and
the Cobham toolkit of this library writes a word by sweeping one once and emitting a block at
every position (`Complexity.eval_blkRunTerm`, `Complexity.eval_lrunTerm`).
`Start/QbfWordStream.lean` puts the code in exactly that shape.  Quantifier prefixes are
concatenations over a range (`Complexity.Qbf.QBF.enc_exBits`, `Complexity.Qbf.QBF.enc_allBits`),
finite conjunctions and disjunctions are concatenations over their case lists
(`Complexity.Qbf.QBF.enc_conjAll`, `Complexity.Qbf.QBF.enc_disjAny`), and the midpoint recursion —
the only genuinely recursive part of the formula, and one with a *single* recursive call —
contributes one block per level: `Complexity.Qbf.QBF.enc_reachF` writes the code of the
reachability formula as `k` copies of `Complexity.Qbf.QBF.reachPre` whose block indices at level
`j` are the closed expressions `Complexity.Qbf.QBF.aAt`, `Complexity.Qbf.QBF.bAt` and `2 + 3 j`,
followed by the code of the base case.  Assembling the pieces,
`Complexity.Qbf.QBF.enc_machineF_stream` exhibits the whole code as a fixed prefix, the codes of
the two machine constraints, the blocks of the levels and the code of the base case.

This is the uniformity statement a compiler needs, and no more: the blocks are still *described*
rather than produced by a Cobham term, so the `PSPACE`-hardness of `TQBF` remains open.
-/

#check @Complexity.Qbf.QBF.enc_exBits
#check @Complexity.Qbf.QBF.enc_allBits
#check @Complexity.Qbf.QBF.enc_conjAll
#check @Complexity.Qbf.QBF.enc_disjAny
#check @Complexity.Qbf.QBF.reachPre
#check @Complexity.Qbf.QBF.enc_reachF_succ
#check @Complexity.Qbf.QBF.enc_reachF
#check @Complexity.Qbf.QBF.enc_machineF_stream

/-!
### Writing a range of blocks, and the quantifier prefixes of the code

`Start/CobhamRange.lean` packages the block-emitting recursion of `Start/CobhamBlock.lean` for the
shape the reduction needs: a word `(List.range n).flatMap W`, one block per index of a range.  The
sweep runs from the right, so the index of a block has to be recovered from the counter, which is
what `Complexity.Cob.dropN` does — dropping as many bits as its first argument is long is a Cobham
function (`Complexity.Cob.eval_dropN`), and on unary words that is truncated subtraction.  The
result is `Complexity.eval_rangeEmitTerm`: **writing one block per index of a range is a Cobham
function** of `1^n` and of a parameter word whose leading ones carry `n`.

`Start/QbfCobPrefix.lean` applies it to the first piece of the code of the reduction formula.
`Complexity.Qbf.QBF.quantPrefixTerm` writes the code of a nest of `n` quantifiers over the
variables `o, …, o + n - 1` from the width and the offset in unary
(`Complexity.Qbf.QBF.eval_quantPrefixTerm`), so the code of `exBits` and of `allBits` is that
value followed by the code of the body (`Complexity.Qbf.QBF.enc_exBits_eval`,
`Complexity.Qbf.QBF.enc_allBits_eval`).
-/

#check @Complexity.Cob.dropN
#check @Complexity.Cob.eval_dropN
#check @Complexity.rangeEmitTerm
#check @Complexity.eval_rangeEmitTerm
#check @Complexity.firstFieldT
#check @Complexity.firstFieldT_eval
#check @Complexity.restFieldT
#check @Complexity.restFieldT_eval
#check @Complexity.restFieldT_eval_concat
#check @Complexity.firstFieldT_eval_concat
#check @Complexity.secondFieldT
#check @Complexity.secondFieldT_eval
#check @Complexity.thirdFieldT
#check @Complexity.thirdFieldT_eval
#check @Complexity.encSt
#check @Complexity.doneFieldT_eval
#check @Complexity.curFieldT_eval
#check @Complexity.ticksFieldT_eval
#check @Complexity.phaseFieldT_eval
#check @Complexity.isMainT
#check @Complexity.isMainT_eval
#check @Complexity.isEscT
#check @Complexity.isEsc2T
#check @Complexity.encFieldFromContent
#check @Complexity.rebuildT_eval
#check @Complexity.setPhaseT_eval
#check @Complexity.stepMainTrueT
#check @Complexity.stepMainTrueT_eval
#check @Complexity.setPhaseT_main_false
#check @Complexity.setPhaseT_esc_false
#check @Complexity.newCurT
#check @Complexity.newCurT_eval
#check @Complexity.stepEscTrueT
#check @Complexity.stepEscTrueT_eval
#check @Complexity.stepEsc2TrueT
#check @Complexity.stepEsc2TrueT_eval
#check @Complexity.newDoneT
#check @Complexity.newDoneT_eval
#check @Complexity.stepEsc2FalseT
#check @Complexity.stepEsc2FalseT_eval
#check @Complexity.stepBitT
#check @Complexity.stepBitT_eval_main_true
#check @Complexity.stepBitT_eval_main_false
#check @Complexity.stepBitT_eval_esc_true
#check @Complexity.stepBitT_eval_esc_false
#check @Complexity.stepBitT_eval_esc2_true
#check @Complexity.stepBitT_eval_esc2_false
#check @Complexity.stepBitT_eval_true
#check @Complexity.stepBitT_eval_false
#check @Complexity.stepBitT_eval_cons'
#check @Complexity.inv_done_len
#check @Complexity.inv_cur_len
#check @Complexity.inv_ticks
#check @Complexity.inv_done_clause_len
#check @Complexity.inv_cur_lit
#check @Complexity.inv_done_lit
#check @Complexity.encClause_length_bound
#check @Complexity.encCnf_length_le
#check @Complexity.encSt_drunFrom_length
#check @Complexity.bdT_eval
#check @Complexity.encDStT
#check @Complexity.encDStT_eval
#check @Complexity.encDStT_drun
#check @Complexity.doneFieldT_eval_drun
#check @Complexity.decodeCnfT
#check @Complexity.decodeCnfT_eval
#check @Complexity.fstProjT
#check @Complexity.fstProjT_eval
#check @Complexity.sndProjT_eval
#check @Complexity.decodeFstT
#check @Complexity.decodeFstT_eval
#check @Complexity.decodeSndT
#check @Complexity.decodeSndT_eval
#check @Complexity.encCnf_injective
#check @Complexity.encClause_injective
#check @Complexity.isPrefixOfT
#check @Complexity.isPrefixOfT_eval
#check @Complexity.Occurs
#check @Complexity.occursT
#check @Complexity.occursT_eval
#check @Complexity.isCanonT
#check @Complexity.isCanonT_eval
#check @Complexity.scanStep2
#check @Complexity.scanStep2_eval
#check @Complexity.initScanT
#check @Complexity.initScanT_eval
#check @Complexity.scanFound
#check @Complexity.scanStep2_iter
#check @Complexity.bndScanT
#check @Complexity.bndScanT_eval
#check @Complexity.scanIterT
#check @Complexity.scanIterT_eval
#check @Complexity.scanGood
#check @Complexity.scanFound_succ
#check @Complexity.scanFound_iff
#check @Complexity.rev_encLit
#check @Complexity.rev_flatMap_encLit
#check @Complexity.parseRev
#check @Complexity.parseRev_eq
#check @Complexity.parseV2
#check @Complexity.parseV2_encLit
#check @Complexity.parseSignTrue
#check @Complexity.parseSignTrue_encLit
#check @Complexity.parseRest
#check @Complexity.parseRest_encLit
#check @Complexity.length_drop1_le
#check @Complexity.parseRev_rest_lt
#check @Complexity.filterRev
#check @Complexity.filterRev_eq_aux
#check @Complexity.filterRev_cons
#check @Complexity.litStream
#check @Complexity.filterRev_litStream
#check @Complexity.filterRev_clause_reverse
#check @Complexity.cmdLenT
#check @Complexity.cmdLenT_eval
#check @Complexity.litLenT_eval
#check @Complexity.take_rep_append
#check @Complexity.litLenTerm_eval
#check @Complexity.litCodeT
#check @Complexity.litCodeT_eval
#check @Complexity.litRestT
#check @Complexity.drop_rep_append
#check @Complexity.litRestT_eval
#check @Complexity.encLit_inj
#check @Complexity.dupBoundT_eval
#check @Complexity.dupT
#check @Complexity.dupT_eval
#check @Complexity.flatMap_dup_length
#check @Complexity.pairWT
#check @Complexity.pairWT_eval
#check @Complexity.fKeepT_eval
#check @Complexity.fOutNewT_eval
#check @Complexity.filterStepT
#check @Complexity.filterStepT_eval
#check @Complexity.litCodeT_nil
#check @Complexity.litRestT_nil
#check @Complexity.filterStepT_nil
#check @Complexity.filterStepT_eval_extra
#check @Complexity.filterInitT
#check @Complexity.filterBoundT
#check @Complexity.filterIterT
#check @Complexity.filterStep_litStream
#check @Complexity.filterIter_aux
#check @Complexity.litStream_length_ge
#check @Complexity.filterStep_iter_nil
#check @Complexity.filterState_length_le
#check @Complexity.filterIterT_aux
#check @Complexity.filterIterT_eval_iter
#check @Complexity.filterIterT_eval
#check @Complexity.filterIterT_snd
#check @Complexity.filterIterT_fst
#check @Complexity.rev_litStream
#check @Complexity.filterBodyT_eval
#check @Complexity.resolventT
#check @Complexity.resolventT_eval
#check @Complexity.encFieldList
#check @Complexity.firstFieldT_fieldList
#check @Complexity.restFieldT_fieldList
#check @Complexity.fieldStepT
#check @Complexity.fieldStepT_eval
#check @Complexity.fieldInitT
#check @Complexity.firstFieldT_nil
#check @Complexity.restFieldT_nil
#check @Complexity.fieldStepT_nil
#check @Complexity.fieldIter_aux
#check @Complexity.fieldMem
#check @Complexity.fieldMem_iff
#check @Complexity.fieldMemStepT
#check @Complexity.fieldMemStepT_eval
#check @Complexity.fieldMemStepT_nil
#check @Complexity.fieldMemStep_iter
#check @Complexity.encClauseStepT
#check @Complexity.encClauseStepT_eval
#check @Complexity.encClauseStep_iter
#check @Complexity.encClauseT
#check @Complexity.encClauseStepT_extra
#check @Complexity.encFieldList_length
#check @Complexity.encClauseStep_state_length
#check @Complexity.encClauseInitT_eval
#check @Complexity.encClause_bound_eval
#check @Complexity.encClauseIterT_eval
#check @Complexity.encClauseT_eval
#check @Complexity.encCnfBoundT_eval
#check @Complexity.encCnfInitT_eval
#check @Complexity.fieldStepT_extra
#check @Complexity.encCnfT
#check @Complexity.encCnfT_eval
#check @Complexity.encFieldT
#check @Complexity.encFieldT_eval
#check @Complexity.seenStepT
#check @Complexity.seenStepT_eval
#check @Complexity.memQueryT
#check @Complexity.memQueryT_eval
#check @Complexity.memStepT_ctx
#check @Complexity.nthFieldT
#check @Complexity.restFieldT_fieldList_drop
#check @Complexity.nthBoundT_eval
#check @Complexity.nthFieldT_eval
#check @Complexity.encLine
#check @Complexity.encLines
#check @Complexity.firstFieldT_total
#check @Complexity.restFieldT_total
#check @Complexity.isClauseCode_iff
#check @Complexity.clauseCodeT_eval
#check @Complexity.posOK_sound
#check @Complexity.posOK_complete
#check @Complexity.rcLineT_eval
#check @Complexity.rcLineOK_sound
#check @Complexity.rcStepT_eval
#check @Complexity.rcIterT_eval
#check @Complexity.rcIter_sound
#check @Complexity.rcIter_lines
#check @Complexity.rcVerT_eval
#check @Complexity.rcVerT_sound
#check @Complexity.rcVerT_complete_dag
#check @Complexity.rcVerT_complete
#check @Complexity.length_encCnf_decode_le
#check @Complexity.rc_toLines_lits_le
#check @Complexity.resolutionPS_isProofSystem
#check @Complexity.resolutionPS_tree
#check (Complexity.resolution_checker : ∃ f : Complexity.Cob, Complexity.IsProofSystem f ∧
  ∀ (x : Complexity.Word) (d : Complexity.Sat.Refutation (Complexity.Sat.decode x)),
    ∃ π, f.eval [π] = x ∧ π.length ≤ 32 * (x.length + 1) * (d.size + 1) ^ 2)
#check @Complexity.lead1_state
#check @Complexity.drop1_state
#check @Complexity.resolvent_len
#check @Complexity.deriv_size_len
#check @Complexity.toLines_clause_len
#check @Complexity.decode_clause_len
#check @Complexity.encDeriv
#check @Complexity.Deriv.weight
#check @Complexity.deriv_lit_mem
#check @Complexity.deriv_pivot_lt
#check @Complexity.encDeriv_le_weight
#check @Complexity.headIsT_eval
#check @Complexity.axContentT_eval
#check @Complexity.resPivotT_eval
#check @Complexity.resChildrenT_eval
#check @Complexity.takeLenT_eval
#check @Complexity.Qbf.QBF.quantPrefixTerm
#check @Complexity.Qbf.QBF.eval_quantPrefixTerm
#check @Complexity.Qbf.QBF.enc_exBits_eval
#check @Complexity.Qbf.QBF.enc_allBits_eval

/-!
### Unary fields, and the block-equality formula as a Cobham term

A block of the code needs several numbers at once — a width, two block indices, an offset — so
`Start/CobhamFields.lean` fixes a format for the parameter word of the emitter: a list of naturals
written in unary, each field terminated by a zero bit (`Complexity.fieldsWord`), with
`Complexity.Cob.fieldTerm` reading the `k`-th of them
(`Complexity.Cob.eval_fieldTerm`).

`Start/QbfCobEqBlock.lean` uses it for the workhorse of the reduction formula,
`Complexity.Qbf.QBF.eqBlock m i j`, which says that two blocks of `m` variables carry the same
word and of which every level of the midpoint recursion contains four.  Its code is one block per
position, holding the variable indices `i * m + l` and `j * m + l` in unary.  The two products are
computed once, outside the sweep, and travel in the parameter word, so that the block written at a
position stays short and the padding constant of the term does not depend on the instance:
`Complexity.Qbf.QBF.idxTerm` writes an index (`Complexity.Qbf.QBF.eval_idxTerm`) and
`Complexity.Qbf.QBF.enc_eqBlock_eval` shows that **the code of `eqBlock m i j` is the value of one
Cobham term at `1^m` and the unary fields `m, i * m, j * m`**, followed by the code of the constant
that closes the conjunction.
-/

#check @Complexity.fieldsWord
#check @Complexity.Cob.fieldTerm
#check @Complexity.Cob.eval_fieldTerm
#check @Complexity.Qbf.QBF.idxTerm
#check @Complexity.Qbf.QBF.eval_idxTerm
#check @Complexity.Qbf.QBF.eqBlockTerm
#check @Complexity.Qbf.QBF.enc_eqBlock_eval

/-!
### The block of a level of the midpoint recursion as a Cobham term

`Start/QbfCobLevel.lean` composes the two previous pieces into the block that one level of the
midpoint recursion contributes to the code, `Complexity.Qbf.QBF.reachPre m a b t`: the three
quantifier prefixes over the scratch blocks and the four block equalities of its antecedent.  The
parameter word of a level (`Complexity.Qbf.QBF.levelParam`) carries the width and the five
products of a block index with the width in unary — the multiplications happen once, outside every
sweep — and the pieces assemble the parameter words they expect out of those fields
(`Complexity.Qbf.QBF.eval_prefixArg`, `Complexity.Qbf.QBF.eval_eqArg`).  The result is
`Complexity.Qbf.QBF.reachPre_eval`: **the block of a level is the value of one Cobham term**,
`Complexity.Qbf.QBF.levelTerm`, at the width in unary and the parameter word of the level, with
padding constants that do not depend on the instance.
-/

#check @Complexity.Qbf.QBF.levelParam
#check @Complexity.Qbf.QBF.eval_prefixArg
#check @Complexity.Qbf.QBF.eval_eqArg
#check @Complexity.Qbf.QBF.levelTerm
#check @Complexity.Qbf.QBF.reachPre_eval

/-!
### The arithmetic the compiler of the reduction needs

The blocks of the reduction depend on *tests* — where a position lies in a configuration, which
position a head marks, which bit of the input is read — so the compiler needs arithmetic, not only
control structure.  `Start/CobhamCond.lean` supplies it: the normalised truth value of a term
(`Complexity.Cob.eval_boolT`), the comparison of two numbers given in unary
(`Complexity.Cob.eval_ltU`, `.eval_leU`, `Complexity.Cob.eval_eqU`) and the reading of the bit of
a word at a unary position (`Complexity.Cob.eval_bitU`).  `Start/CobhamUnary.lean` adds unary
successor, predecessor, sum and minimum, and the assembly of a parameter word out of terms
computing its fields (`Complexity.Cob.eval_fieldsT`); `Start/CobhamFieldsApp.lean` lets such a
parameter word carry a word after its fields, so that the input of the simulated machine travels
inside it (`Complexity.Cob.eval_fieldTerm_app`, `Complexity.Cob.eval_tailWord`).
-/

#check @Complexity.Cob.eval_boolT
#check @Complexity.Cob.eval_ltU
#check @Complexity.Cob.eval_leU
#check @Complexity.Cob.eval_eqU
#check @Complexity.Cob.eval_bitU
#check @Complexity.Cob.eval_uSucc
#check @Complexity.Cob.eval_uAdd
#check @Complexity.Cob.eval_fieldsT
#check @Complexity.Cob.eval_fieldTerm_app
#check @Complexity.Cob.eval_tailWord

/-!
### The reduction formula at an arbitrary depth

`Start/QbfMachineDepth.lean` frees the reduction formula from the exact depth of the midpoint
recursion: `Complexity.Qbf.QBF.machineFk M x s k` is correct at every depth `k` at or above
`Complexity.Qbf.savitchDepth` (`Complexity.Qbf.QBF.eval_machineFk`), it is closed
(`Complexity.Qbf.QBF.closed_machineFk`), and it is a true closed formula exactly when the machine
accepts the input (`Complexity.Qbf.QBF.tqbf_machineFk_iff`).  This is what lets the compiler use a
depth which is a convenient polynomial of the length of the input rather than the exact one.
-/

#check @Complexity.Qbf.QBF.eval_machineFk
#check @Complexity.Qbf.QBF.closed_machineFk
#check @Complexity.Qbf.QBF.tqbf_machineFk_iff

/-!
### Every constraint of the reduction is written by a Cobham term

The code of the reduction formula is a concatenation of blocks, and each family of blocks is now
*computed*, by one term whose padding constants do not depend on the instance, so that a single
term serves every machine, width, block index and level.

* `Start/QbfCobCfg.lean` — the configuration-block formulas, one conjunct per position of a block:
  `Complexity.Qbf.QBF.enc_cfgF_eval` and `Complexity.Qbf.QBF.enc_tgtF_eval`.
* `Start/QbfCobStepCase.lean` — one case of the step formula, guarded by the transition relation:
  `Complexity.Qbf.QBF.eval_stepCaseTerm`, and `Complexity.Qbf.QBF.eval_caseTerm`, which contributes
  the block exactly when the case belongs to the list of cases.
* `Start/QbfCobStep.lean` — the sweeps over the situations assemble the whole step formula:
  `Complexity.Qbf.QBF.enc_stepF_eval`.
* `Start/QbfCobInitAcc.lean` — the initial and the accepting constraints:
  `Complexity.Qbf.QBF.enc_initF_eval`, `Complexity.Qbf.QBF.enc_accF_eval`.
* `Start/QbfCobLevels.lean` — the sweep over the levels of the midpoint recursion, whose six fields
  are affine in the level: `Complexity.Qbf.QBF.eval_levelsT`.
* `Start/QbfCobMachine.lean` — the concatenation of all of them:
  `Complexity.Qbf.QBF.enc_machineFk_eval`, **the code of the reduction formula is the value of one
  Cobham term** at the input and a parameter word.
-/

#check @Complexity.Qbf.QBF.enc_cfgF_eval
#check @Complexity.Qbf.QBF.enc_tgtF_eval
#check @Complexity.Qbf.QBF.eval_stepCaseTerm
#check @Complexity.Qbf.QBF.eval_caseTerm
#check @Complexity.Qbf.QBF.enc_stepF_eval
#check @Complexity.Qbf.QBF.enc_initF_eval
#check @Complexity.Qbf.QBF.enc_accF_eval
#check @Complexity.Qbf.QBF.eval_levelsT
#check @Complexity.Qbf.QBF.enc_machineFk_eval

/-!
### `TQBF` is `PSPACE`-hard

`Start/QbfCobReduction.lean` removes the parameter word.  For a machine running in polynomial
space every field of that word is a polynomial in the length of the input, and a polynomial in
unary is a Cobham function of the input (`Complexity.Cob.eval_onesT`, `.eval_powT`, `.eval_nsmulT`),
so the reduction is a single Cobham term applied to the input alone
(`Complexity.Qbf.QBF.redTerm`, `Complexity.Qbf.QBF.eval_redTerm`) — that is, a polynomial-time
many-one reduction in the sense of `Complexity.PolyManyOne`.  Hence
`Complexity.Qbf.QBF.npspaceHard_tqbfLang` and `Complexity.Qbf.QBF.pspaceHard_tqbfLang`: **every
language in (nondeterministic) polynomial space reduces to `TQBF` in polynomial time.**
-/

#check @Complexity.Cob.eval_onesT
#check @Complexity.Cob.eval_powT
#check @Complexity.Cob.eval_nsmulT
#check @Complexity.Qbf.QBF.redTerm
#check @Complexity.Qbf.QBF.eval_redTerm
#check @Complexity.Qbf.QBF.npspaceHard_tqbfLang
#check @Complexity.Qbf.QBF.pspaceHard_tqbfLang

/-!
### What hardness buys

`Start/QbfHard.lean` packages hardness as a property of a language
(`Complexity.Space.PSPACEHard`, `.NPSPACEHard`, and `Complexity.Space.PSPACEComplete` for hardness
together with membership) and draws the consequences.  Hardness travels along reductions
(`Complexity.Space.PSPACEHard.of_reduction`), so every language `TQBF` reduces to is hard as well;
and a hard language decided in polynomial time decides the whole class
(`Complexity.Space.PSPACEHard.inP_of_inP`).  For `TQBF` itself,
`Complexity.Space.pspace_inP_of_tqbf_inP` says that a polynomial-time algorithm for `TQBF` would
decide every language of polynomial space in polynomial time, and
`Complexity.Space.tqbf_not_inP` is the contrapositive.

The boundary, recorded here as everywhere: `Complexity.Space.PSPACEComplete
Complexity.Qbf.tqbfLang` is *not* proved, because the membership `TQBF ∈ PSPACE` would need the
evaluating stack machine of `Start/Qbf.lean` compiled into the offline machine of
`Start/SpaceMachine.lean`.
-/

#check @Complexity.Space.PSPACEHard
#check @Complexity.Space.NPSPACEHard
#check @Complexity.Space.PSPACEComplete
#check @Complexity.Space.pspaceHard_tqbfLang'
#check @Complexity.Space.npspaceHard_tqbfLang'
#check @Complexity.Space.PSPACEHard.of_reduction
#check @Complexity.Space.PSPACEHard.inP_of_inP
#check @Complexity.Space.pspace_inP_of_tqbf_inP
#check @Complexity.Space.pspace_eq_inP_of_tqbf_inP
#check @Complexity.Space.tqbf_not_inP

/-!
### The memory of the evaluator, measured against the length of the code

A membership `TQBF ∈ PSPACE` is a statement about the *code* of a formula, so the memory of the
evaluating stack machine has to be bounded by a polynomial in the length of that code and not only
in the size of the formula.  `Start/QbfCodeSpace.lean` supplies the comparison: the code spends at
least one bit per node and writes every variable index in unary, so the size, the variable bound
and the height of a formula are all bounded by the length of its code
(`Complexity.Qbf.QBF.size_le_length_enc`, `.varBound_le_length_enc`, `.height_lt_length_enc`), and
therefore deciding a closed formula costs at most `2 n² + 3 n` bits for `n` the length of its code
(`Complexity.Qbf.tqbf_memBits_le_length_enc`, `Complexity.Qbf.tqbf_memBits_le_length`).  What is
still missing for the membership itself is the compilation of that stack machine into the offline
machine of `Start/SpaceMachine.lean`.
-/

#check @Complexity.Qbf.QBF.size_le_length_enc
#check @Complexity.Qbf.QBF.varBound_le_length_enc
#check @Complexity.Qbf.QBF.height_lt_length_enc
#check @Complexity.Qbf.tqbf_memBits_le_length_enc
#check @Complexity.Qbf.tqbf_memBits_le_length

/-!
### Arithmetization of quantified Boolean formulas

The first algebraic step of Shamir's `IP = PSPACE`.  `Start/QbfArith.lean` sends a formula to an
element of an arbitrary commutative ring (`Complexity.Qbf.QBF.arith`): negation to `1 - a`,
conjunction to a product, disjunction and `∃` to the dual product, `∀` to the product of the values
at `0` and `1`.  On `0/1` values it computes the truth value exactly
(`Complexity.Qbf.QBF.arith_bool`), so a closed formula is true iff its arithmetization is `1` in any
nontrivial commutative ring (`Complexity.Qbf.QBF.tqbf_iff_arith`); the same map lands in
multivariate polynomials (`Complexity.Qbf.QBF.arithPoly`, `.eval_arithPoly`).  The one-round
soundness of sum-check is `Polynomial.card_eval_eq_le`: distinct polynomials of degree `≤ d` over a
finite field agree on at most `d` points.  The degree reduction and the protocol itself are still
open (task board, milestone M21).
-/

#check @Complexity.Qbf.QBF.arith
#check @Complexity.Qbf.QBF.arith_bool
#check @Complexity.Qbf.QBF.tqbf_iff_arith
#check @Complexity.Qbf.QBF.arithPoly
#check @Complexity.Qbf.QBF.eval_arithPoly
#check @Polynomial.card_eval_eq_le
#check @Polynomial.card_eval_eq_le_div

/-!
### From a bounded-memory abstract machine to an offline machine

Several abstract machines of the library carry their own memory bound — the evaluator of
`Start/Qbf.lean`, the Krivine machine with a shared heap, Savitch's recursion — and what separates
each bound from a statement about `Complexity.Space.DSPACE` is an offline machine running the
abstract one.  `Start/SpaceCompile.lean` proves the run-level half of that simulation once.  A
client supplies one bridge statement, `Complexity.Space.Realizes`: each abstract step is carried
out by a segment of a deterministic offline machine between the encodings of the two states, all
of whose intermediate configurations fit in the bound and are non-accepting
(`Complexity.Space.Machine.Seg`), and halting states are encoded by halting configurations.  From
it follow acceptance (`Complexity.Space.Realizes.accepts_iff`), the bound on *every* reachable
configuration (`Complexity.Space.Realizes.spaceBoundedOn`), and membership in `DSPACE` and
`PSPACE` (`Complexity.Space.Realizes.dspace`, `.pspace`).  Nothing is lost:
`Complexity.Space.dspace_iff_realizes` says that `DSPACE s` is exactly the class of languages of
realized abstract machines.

The step-level half cannot be proved once — a finite control cannot compute an arbitrary
transition function — so `Start/SpaceProg.lean` makes it writable: structured tape programs
(`Complexity.Space.Prog`: actions, sequencing, conditionals, while loops) with a big-step semantics
that carries a side condition on every configuration (`Complexity.Space.Prog.Exec`, with the while
rule `Complexity.Space.Prog.Exec.loop_of_variant`), compiled into transition tables with a proved
compiler (`Complexity.Space.Prog.path_of_exec`) into well-formed deterministic machines
(`Complexity.Space.Prog.machine_wellFormed`, `.machine_deterministic`).  For a program
`loop t body`, `Complexity.Space.Prog.realizes_loop` and `.dspace_loop` reduce a client's whole
obligation to one bridge lemma: the body executes each abstract step on the encoding of the state.
`Start/SpaceProgDemo.lean` runs the pipeline end to end on `{x | true ∈ x} ∈ DSPACE 1`
(`Complexity.Space.Demo.dspace_hasTrue`).  What remains for `TQBF ∈ PSPACE` is exactly that bridge
lemma for the evaluator of `Start/Qbf.lean`: a tape program performing one of its steps on a
binary encoding of its state.
-/

#check @Complexity.Space.Realizes
#check @Complexity.Space.Machine.steps_det
#check @Complexity.Space.Realizes.reach_code
#check @Complexity.Space.Realizes.onRun
#check @Complexity.Space.Realizes.accepts_iff
#check @Complexity.Space.Realizes.spaceBoundedOn
#check @Complexity.Space.Realizes.dspace
#check @Complexity.Space.Realizes.pspace
#check @Complexity.Space.realizes_self
#check @Complexity.Space.dspace_iff_realizes
#check @Complexity.Space.Prog.Exec.loop_of_variant
#check @Complexity.Space.Prog.path_of_exec
#check @Complexity.Space.Prog.machine_wellFormed
#check @Complexity.Space.Prog.machine_deterministic
#check @Complexity.Space.Prog.loop_seg
#check @Complexity.Space.Prog.loop_exit
#check @Complexity.Space.Prog.realizes_loop
#check @Complexity.Space.Prog.dspace_loop
#check @Complexity.Space.Demo.exec_step
#check @Complexity.Space.Demo.scan_accepts_iff
#check @Complexity.Space.Demo.dspace_hasTrue

/-!
### Relativization: polynomial time with an oracle

`Start/OracleCob.lean` relativizes the time side of the library.  Polynomial time is Cobham's
class here, so an oracle machine is a Cobham term with one extra constructor, `Complexity.CobQ`,
whose `query` asks the oracle about its first argument.  Evaluation returns the value *and* the
list of words the oracle was asked about (`Complexity.CobQ.run`, `.eval`, `.queries`), because a
diagonalization needs the queries and not only the answer.  Three bounds hold with constants that
do not depend on the oracle: the output is polynomially long (`Complexity.CobQ.polyLen`), the
**number** of queries is polynomially bounded (`Complexity.CobQ.polyQueryCount`) — this is what
makes the queried set too small to exhaust the words of a given length — and every queried word is
polynomially long (`Complexity.CobQ.polyQueryLen`).  The **use principle** is
`Complexity.CobQ.run_congr`: two oracles agreeing on the words actually queried give the same run.

`Start/OracleClasses.lean` defines the relativized classes `Complexity.InP_rel` and
`Complexity.InNP_rel` and shows that they relativize the unrelativized ones: an ordinary Cobham
term is an oracle term that asks nothing (`Complexity.CobQ.eval_ofCob`), an oracle term run with
the empty oracle is an ordinary Cobham term (`Complexity.CobQ.eval_erase`), and hence
`Complexity.inP_rel_empty_iff` and `Complexity.inNP_rel_empty_iff` give back `P` and `NP`, while
`Complexity.InP.to_rel` and `Complexity.InNP.to_rel` give `P ⊆ P^A` and `NP ⊆ NP^A` for every `A`.
`Complexity.inNP_rel_of_inP_rel` is `P^A ⊆ NP^A`, and `Complexity.inP_rel_oracle` is the point of
the exercise: the oracle itself is decided in `P^A`.

`Start/OracleSpace.lean` relativizes the space side: the offline machine of
`Start/SpaceMachine.lean` with a query tape that counts towards the space bound
(`Complexity.Space.OMachine`), the classes `Complexity.Space.ODSPACE`,
`Complexity.Space.InPSPACE_rel`, and the embedding of the unrelativized model as the machines that
never query (`Complexity.Space.ofMachine_accepts_iff`), whence
`Complexity.Space.inPSPACE_rel_of_pspace` : `PSPACE ⊆ PSPACE^A` for every oracle.
-/

#check @Complexity.CobQ.run
#check @Complexity.CobQ.eval
#check @Complexity.CobQ.queries
#check @Complexity.CobQ.polyLen
#check @Complexity.CobQ.polyQueryCount
#check @Complexity.CobQ.polyQueryLen
#check @Complexity.CobQ.run_congr
#check @Complexity.CobQ.eval_ofCob
#check @Complexity.CobQ.eval_erase
#check @Complexity.InP_rel
#check @Complexity.InNP_rel
#check @Complexity.inP_rel_empty_iff
#check @Complexity.inNP_rel_empty_iff
#check @Complexity.InP.to_rel
#check @Complexity.InNP.to_rel
#check @Complexity.inNP_rel_of_inP_rel
#check @Complexity.inP_rel_oracle
#check @Complexity.Space.OMachine
#check @Complexity.Space.ODSPACE
#check @Complexity.Space.InPSPACE_rel
#check @Complexity.Space.ofMachine_accepts_iff
#check @Complexity.Space.inPSPACE_rel_of_pspace

/-!
### The counting step of a diagonalization against oracle machines

`Start/OracleDiag.lean` proves the combinatorial fact a separating oracle is built on: a
polynomial-time oracle machine, on arguments of length at most `n`, asks the oracle about fewer
than `2 ^ n` words once `n` is large, so some word of length `n` is never asked about and remains
free to be decided afterwards.  It rests on `Complexity.PolyMono.lt_two_pow` (a monotone
polynomial bound is eventually below the exponential), on `Complexity.card_words_of_length` (there
are `2 ^ n` words of length `n`) and on the query count of `Complexity.CobQ.polyQueryCount`; the
statement is `Complexity.CobQ.exists_word_not_queried`, with
`Complexity.CobQ.exists_word_not_queried_unary` for the unary inputs that the
Baker–Gill–Solovay language uses.
-/

#check @Complexity.exists_mul_pow_lt_two_pow
#check @Complexity.PolyMono.lt_two_pow
#check @Complexity.card_words_of_length
#check @Complexity.exists_word_length_not_mem
#check @Complexity.CobQ.exists_word_not_queried
#check @Complexity.CobQ.exists_word_not_queried_unary

/-!
### The oracle machines are enumerated

`Start/OracleEnum.lean` codes the oracle Cobham terms by naturals (`Complexity.CobQ.code`, the
constructor paired with the codes of the parts, the list of a composition coded by the encoding of
lists of naturals) and proves the code injective (`Complexity.CobQ.code_injective`).  The type is a
nested inductive, so the `Countable` deriving handler does not apply to it; with the code, the
terms are countable and hence enumerated by a surjection `ℕ → Complexity.CobQ`
(`Complexity.CobQ.exists_enumeration`), which is what a stage-wise diagonalization runs through.
-/

#check @Complexity.CobQ.code
#check @Complexity.CobQ.code_injective
#check @Complexity.CobQ.exists_enumeration

/-!
### An oracle that separates: `P^B ≠ NP^B`

`Start/BakerGillSolovay.lean` carries out the separating half of Baker–Gill–Solovay.  The language
is the standard one, `Complexity.BGS.langB`: an input `x` is accepted when some word of length
`|x|` lies in the oracle.  It is in `NP^B` for every oracle — guess the word and ask
(`Complexity.BGS.inNP_rel_langB`).  The oracle itself is built in stages
(`Complexity.BGS.stage`) against the enumeration of `Start/OracleEnum.lean`: at stage `e + 1` the
`e`-th oracle Cobham term is run on the unary input `1 ^ n` for an `n` above everything decided so
far, with the finite oracle built up to that point; if it accepts, no word of length `n` is ever
added, and if it rejects, a word of length `n` that the run never asked about is added
(`Complexity.CobQ.exists_word_not_queried_unary`).  The run does not notice the change, by the use
principle `Complexity.CobQ.run_congr`, so the term fails to decide the language at `1 ^ n`; since
the enumeration is onto, no term decides it (`Complexity.BGS.not_inP_rel_langB`).  Hence
`Complexity.bgs_different`: there is an oracle `B` with `P^B ≠ NP^B`.
-/

#check @Complexity.BGS.langB
#check @Complexity.BGS.stage
#check @Complexity.BGS.oracleB
#check @Complexity.BGS.inNP_rel_langB
#check @Complexity.BGS.not_inP_rel_langB
#check @Complexity.bgs_different

/-!
### The relativization barrier

`Start/Relativization.lean` says what it means for a statement about the classes to relativize
(`Complexity.Relativizes`: it holds with every oracle attached) and draws the consequence of the
separating oracle: `Complexity.peqnp_does_not_relativize`, no argument whose conclusion survives
every oracle proves `P = NP`.  The companion half uses the collapsing oracle of
`Start/CollapsingOracle.lean`: `Complexity.Collapse.oracleC` answers, on a padded query
`1^K 0 1^L 0 1^c 0 x`, whether the verifier with code `c`, run with the oracle restricted to
shorter words, accepts `(x, w)` for some `|w| ≤ L`; its fixed-point equation is
`Complexity.Collapse.oracleC_eq`, and `Complexity.Collapse.peqNP_rel_oracleC` decides every
`NP^A` language in `P^A` by one query, so `Complexity.bgs_equal` gives an oracle with
`P^A = NP^A`.  Hence `Complexity.pnenp_does_not_relativize` and, with no hypothesis,
`Complexity.no_relativizing_resolution`: neither `P = NP` nor `P ≠ NP` relativizes.
-/

#check @Complexity.Collapse.oracleC
#check @Complexity.Collapse.oracleC_eq
#check @Complexity.Collapse.peqNP_rel_oracleC
#check @Complexity.bgs_equal

#check @Complexity.Relativizes
#check @Complexity.PneNP_rel
#check @Complexity.peqnp_does_not_relativize
#check @Complexity.pnenp_does_not_relativize_of
#check @Complexity.pnenp_does_not_relativize
#check @Complexity.no_relativizing_resolution

/-!
### Tape programs with an oracle, and `NP^A ⊆ PSPACE^A`

`Start/OracleProg.lean` extends the tape programs by query-tape instructions
(`Complexity.Space.OProg`: append the scanned bit to the query tape, ask the oracle and branch on
the answer), compiles them into well-formed deterministic oracle machines
(`Complexity.Space.OProg.omachine`) and turns an execution into membership in `DSPACE^A`
(`Complexity.Space.OProg.odspace_of_oexec`).  `Start/OracleProgLib.lean` lifts the whole
combinator library of the unrelativized programs (`Complexity.Space.OProg.ORunsQ.lift`) and adds
the query gadget `Complexity.Space.OProg.queryReg`; `Start/OracleCobSpace.lean` extends the
Cobham compiler to oracle terms (`Complexity.Space.OProg.compileQ`, correct by
`Complexity.Space.OProg.compileQOK`).  `Start/OracleNPSpace.lean` gives `P^A ⊆ PSPACE^A` and, by a
loop over all witnesses of polynomially bounded length, **`NP^A ⊆ PSPACE^A`** for every oracle.
-/

#check @Complexity.Space.OProg.odspace_of_oexec
#check @Complexity.Space.OProg.ORunsQ.lift
#check @Complexity.Space.OProg.oruns_queryReg
#check @Complexity.Space.OProg.compileQOK
#check @Complexity.Space.OProg.inPSPACE_rel_of_oruns
#check @Complexity.Space.inPSPACE_rel_of_inP_rel
#check @Complexity.Space.inPSPACE_rel_of_inNP_rel

/-!
### The use of an oracle computation

`Start/OracleUse.lean` turns the existential use principle of `Start/OracleMachine.lean` into a
function.  `Lambda.Oracle.useStage` is the least stage at which the search defining
`Lambda.Oracle.evalOracle` succeeds and `Lambda.Oracle.use` is one more than it;
`Lambda.Oracle.useStage_le_of_isSome` is its minimality,
`Lambda.Oracle.evalOracle_eq_of_agree_below_use` is the use principle with that explicit bound —
an oracle agreeing below the use gives the same computation — and
`Lambda.Oracle.use_eq_of_agree_below_use` adds that the use itself is unchanged, which is what a
strategy protecting a computation needs.
-/

#check @Lambda.Oracle.Converges
#check @Lambda.Oracle.useStage
#check @Lambda.Oracle.use
#check @Lambda.Oracle.useStage_le_of_isSome
#check @Lambda.Oracle.evalOracle_eq_of_agree_below_use
#check @Lambda.Oracle.use_eq_of_agree_below_use

/-!
### Requirements, injury and the finite injury lemma

`Start/Priority.lean` is the frame a priority construction runs in.  A construction
(`Lambda.Priority.Construction`) is a primitive recursive increasing sequence of finite
approximations, and the set it enumerates is c.e. (`Lambda.Priority.Construction.rePred_set`).  A
requirement (`Lambda.Priority.Requirement`) is a predicate on the approximation; it is *met at* a
stage when the approximation satisfies it, *injured at* a stage when it is satisfied there and no
longer at the next stage, and *met* when it is satisfied from some stage on — and a requirement
satisfied once and never injured again is met
(`Lambda.Priority.Requirement.met_of_not_injured`).

`Lambda.Priority.Injury` packages the priority ordering: requirements are indexed by the naturals,
a smaller index having the higher priority, a requirement is injured exactly when one of higher
priority acts, and the single hypothesis is that a requirement acts twice only with an injury in
between.  From that, `Lambda.Priority.Injury.acts_finite` — **each requirement acts only finitely
often** — and hence `Lambda.Priority.Injury.injured_finite` and
`Lambda.Priority.Injury.exists_final_stage`: from some stage on a requirement neither acts nor is
injured, which is the hypothesis `Lambda.Priority.Injury.requirements_met` turns into "every
requirement is met".
-/

#check @Lambda.Priority.Construction
#check @Lambda.Priority.Construction.rePred_set
#check @Lambda.Priority.Requirement
#check @Lambda.Priority.Requirement.InjuredAt
#check @Lambda.Priority.Requirement.met_of_not_injured
#check @Lambda.Priority.Injury
#check @Lambda.Priority.Injury.acts_finite
#check @Lambda.Priority.Injury.injured_finite
#check @Lambda.Priority.Injury.exists_final_stage
#check @Lambda.Priority.Injury.requirements_met

/-!
`Start/CobhamPspace.lean` proves **P ⊆ PSPACE** across the two models of the library: the class
`P` is defined by Cobham terms, the class `PSPACE` by space-bounded offline machines.  The bridge
is a compiler of Cobham terms into tape programs (`Complexity.Space.compile`, correct by
`Complexity.Space.compileOK`, in space `(Cob.spaceW c N + 3)(2K + 1)` with `Cob.spaceW c`
polynomial), built on a reusable combinator layer: exact-state specifications of tape programs
with their composition rules (`Complexity.Space.Prog.Runs`, `Start/SpaceProgLib.lean`), a register
file laid out in tracks with its primitives — clear, copy, append, prepend, pop-and-branch,
truncate, while-nonempty, input copy (`Start/SpaceProgTracks.lean`) — and the passage from a
specification to `DSPACE`/`PSPACE` (`Complexity.Space.Prog.dspace_of_runs`,
`Start/SpaceProgDecide.lean`).
-/

#check @Complexity.Space.Prog.Runs
#check @Complexity.Space.Prog.Runs.loop_stages
#check @Complexity.Space.Tracks.runs_whileNE
#check @Complexity.Space.Prog.dspace_of_runs
#check @Complexity.Space.compileOK
#check @Complexity.Space.runs_cobDecider
#check @Complexity.Space.pspace_of_inP

/-!
### `TQBF` is `PSPACE`-complete

`Start/CobhamIterate.lean` runs on a tape an iteration whose initial state and step are Cobham
terms: `Complexity.Space.pspace_of_cobIter` puts in `PSPACE` every language decided by iterating a
Cobham step, through states of polynomially bounded size, however many rounds the iteration takes.
`Start/QbfEvalMachine.lean` gives an evaluator of quantified Boolean formulas working on words
(`Complexity.Qbf.EvalW.qstep`): from the initial state it halts on every word
(`Complexity.Qbf.EvalW.halts`), accepts exactly the words of `Complexity.Qbf.tqbfLang`
(`Complexity.Qbf.EvalW.accepts_iff`), and every reachable state satisfies an invariant bounding
all its components polynomially (`Complexity.Qbf.EvalW.inv_iterate`).  `Start/QbfEvalCob.lean`
writes the step of that evaluator as six Cobham terms (`Complexity.Qbf.EvalW.eval_stepT`), so
that the iteration of the terms is the run of the evaluator (`Complexity.Qbf.EvalW.cobIter_eq`).
Together: **`TQBF ∈ PSPACE`** (`Complexity.Qbf.tqbf_pspace`) and, with the hardness of
`Start/QbfHard.lean`, **`TQBF` is `PSPACE`-complete** (`Complexity.Space.pspaceComplete_tqbfLang`).
-/

#check @Complexity.Space.pspace_of_cobIter
#check @Complexity.Qbf.EvalW.halts
#check @Complexity.Qbf.EvalW.accepts_iff
#check @Complexity.Qbf.EvalW.inv_iterate
#check @Complexity.Qbf.EvalW.eval_stepT
#check @Complexity.Qbf.EvalW.cobIter_eq
#check @Complexity.Qbf.tqbf_pspace
#check @Complexity.Space.pspaceComplete_tqbfLang
#check @Complexity.Qbf.pspaceComplete_TQBF

/-!
### Löb's theorem and the second incompleteness theorem, abstractly

`Start/AbstractLob.lean` derives both from the Hilbert–Bernays–Löb derivability conditions and the
diagonal lemma, for an abstract theory with a provability operator
(`Lambda.Lob.ProvabilitySystem`): **Löb's theorem** `⊢ □B → B ⟹ ⊢ B`
(`Lambda.Lob.ProvabilitySystem.lob`), its formalized version `⊢ □(□B → B) → □B`
(`Lambda.Lob.ProvabilitySystem.lob_internal`) and **the second incompleteness theorem**: a
consistent system does not prove `□⊥ → ⊥` (`Lambda.Lob.ProvabilitySystem.not_thm_con`).  The
hypotheses are satisfiable by a consistent system
(`Lambda.Lob.ProvabilitySystem.trueBox_consistent`).
-/

#check @Lambda.Lob.ProvabilitySystem
#check @Lambda.Lob.ProvabilitySystem.lob
#check @Lambda.Lob.ProvabilitySystem.lob_internal
#check @Lambda.Lob.ProvabilitySystem.not_thm_con
#check @Lambda.Lob.ProvabilitySystem.not_thm_reflection
#check @Lambda.Lob.ProvabilitySystem.trueBox_consistent

/-!
### Resolution: soundness and refutational completeness

`Start/Resolution.lean` defines resolution derivations from a CNF of `Start/Sat.lean`
(`Complexity.Sat.Deriv`, with their size `Complexity.Sat.Deriv.size`) and proves **soundness** —
a CNF with a refutation is unsatisfiable (`Complexity.Sat.unsat_of_refutation`) — and
**refutational completeness** — every unsatisfiable CNF has a refutation
(`Complexity.Sat.refutation_of_unsat`), by the Davis–Putnam elimination of one variable at a time
with the lifting lemma `Complexity.Sat.Deriv.lift`.
-/

#check @Complexity.Sat.Deriv
#check @Complexity.Sat.Deriv.size
#check @Complexity.Sat.Deriv.sound
#check @Complexity.Sat.unsat_of_refutation
#check @Complexity.Sat.Deriv.lift
#check @Complexity.Sat.refutation_of_unsat
#check @Complexity.Sat.refutation_iff_unsat
#check @Complexity.Sat.refutation_mono
#check @Complexity.Sat.Deriv.mono
#check @Complexity.Sat.Deriv.size_pos

/-!
### Degree reduction: Shen's linearization operators

`Start/QbfLinearize.lean` inserts a linearization `L_j f = x_j f[x_j:=1] + (1-x_j) f[x_j:=0]`
(`Complexity.Qbf.linOp`) of every variable after every quantifier of a formula
(`Complexity.Qbf.QBF.toOp`, an expression of `Complexity.Qbf.Op`).  On `0/1` points the result has
the value of the arithmetization (`Complexity.Qbf.QBF.eval_toOp_bool`), so a closed formula is
true iff its operator tree evaluates to `1` (`Complexity.Qbf.QBF.tqbf_iff_toOp`), and **every
univariate restriction met in the protocol has degree at most `2 · size p`**
(`Complexity.Qbf.QBF.roundDeg_toOp`), against the doubling at every quantifier without it.
-/

#check @Complexity.Qbf.linOp
#check @Complexity.Qbf.linOp_eq_of_bool
#check @Complexity.Qbf.uniDeg_linOp_self
#check @Complexity.Qbf.UniDeg
#check @Complexity.Qbf.Op.eval
#check @Complexity.Qbf.Op.RoundDeg
#check @Complexity.Qbf.QBF.toOp
#check @Complexity.Qbf.QBF.size_toOp
#check @Complexity.Qbf.QBF.eval_toOp_bool
#check @Complexity.Qbf.QBF.tqbf_iff_toOp
#check @Complexity.Qbf.QBF.uniDeg_toOp
#check @Complexity.Qbf.QBF.roundDeg_toOp

/-!
### Interactive proofs

`Start/InteractiveProof.lean` defines the class `IP` (`Complexity.IP`): the verifier
(`Complexity.Verifier`) is given by Cobham terms computing the number of rounds, the number of
private random bits, the message-length bound, its next message and its verdict; the prover
(`Complexity.Prover`) is an arbitrary function of the transcript; the acceptance probability
(`Complexity.Verifier.accProb`) is the fraction of random words of the prescribed length on which
the verifier accepts, counted by `Complexity.cntL` (`Start/CountProb.lean`, with
`Complexity.cntL_eq_card`).  Completeness `≥ 2/3`, soundness `≤ 1/3`.  Sanity:
`NP ⊆ IP` (`Complexity.inIP_of_inNP`) and `IP` is closed under polynomial-time reductions
(`Complexity.IP.of_reduction`); transcripts are polynomially long
(`Complexity.Verifier.length_transcript_le`).
-/

#check @Complexity.cntL
#check @Complexity.cntL_eq_card
#check @Complexity.sumL_append
#check @Complexity.encMsg
#check @Complexity.Verifier
#check @Complexity.Prover
#check @Complexity.Verifier.transcript
#check @Complexity.Verifier.accProb
#check @Complexity.Verifier.length_transcript_le
#check @Complexity.IP
#check @Complexity.inIP_of_inNP
#check @Complexity.IP.of_reduction

/-!
### The sum-check protocol as a game

`Start/SumCheck.lean` runs Shamir–Shen's protocol on an operator tree over a finite field
(`Complexity.Qbf.run`): at a round the prover sends the coefficient list of a univariate
polynomial of degree at most `d`, the verifier checks it against the current claim and draws a
random point.  **Completeness** (`Complexity.Qbf.run_honest`, `Complexity.Qbf.scProb_honest`):
the honest prover (`Complexity.Qbf.honest`) is always accepted on a true claim.  **Soundness**
(`Complexity.Qbf.cntL_run_false`, `Complexity.Qbf.scProb_le`): on a false claim every prover is
accepted with probability at most `d · rounds / |F|`.  For a formula
(`Complexity.Qbf.tqbf_sumcheck_complete`, `Complexity.Qbf.tqbf_sumcheck_sound`): probability `1`
for true closed formulas, at most `2 · size · (N + 1) · size / |F|` for false ones.
-/

#check @Complexity.Qbf.evalL
#check @Complexity.Qbf.Strat
#check @Complexity.Qbf.run
#check @Complexity.Qbf.scProb
#check @Complexity.Qbf.honest
#check @Complexity.Qbf.run_honest
#check @Complexity.Qbf.scProb_honest
#check @Complexity.Qbf.cntL_run_false
#check @Complexity.Qbf.scProb_le
#check @Complexity.Qbf.tqbf_sumcheck_complete
#check @Complexity.Qbf.tqbf_sumcheck_sound

/-!
### Field arithmetic as Cobham terms

`Start/FieldCob.lean` writes elements of `ZMod p` in unary (the field size is polynomial, so
this costs polynomial length) and gives the field operations as Cobham terms correct against
`ZMod p` (`Complexity.Cob.eval_fAdd`, `.eval_fMul`, `.eval_fSub` with `Complexity.zmod_fAdd`,
`.zmod_fMul`, `.zmod_fSub`), Horner evaluation of a coefficient list at a point
(`Complexity.Cob.eval_polyEvalT`, `Complexity.zmod_hornerN`), primality by trial division
(`Complexity.Cob.eval_isPrimeT`) and a prime in `(m, 2m]` found from `1^m`
(`Complexity.Cob.eval_findPrimeT`).
-/

#check @Complexity.Cob.fAdd
#check @Complexity.Cob.fMul
#check @Complexity.Cob.fSub
#check @Complexity.Cob.eval_fAdd
#check @Complexity.Cob.eval_fMul
#check @Complexity.Cob.eval_fSub
#check @Complexity.zmod_fAdd
#check @Complexity.zmod_fMul
#check @Complexity.zmod_fSub
#check @Complexity.Cob.polyEvalT
#check @Complexity.Cob.eval_polyEvalT
#check @Complexity.zmod_hornerN
#check @Complexity.Cob.isPrimeT
#check @Complexity.Cob.eval_isPrimeT
#check @Complexity.Cob.findPrimeT
#check @Complexity.Cob.eval_findPrimeT

/-!
### Iterating a Cobham term polynomially often

`Start/CobhamTimeIter.lean`: `Complexity.Cob.iterT` runs a step term `|w|` times from an initial
state, by bounded recursion on notation over the counter `w`; `Complexity.Cob.eval_iterT` — it
computes the `|w|`-fold iterate whenever every intermediate state fits in the bound.  This is the
time-model counterpart of `Start/CobhamIterate.lean`.
-/

#check @Complexity.Cob.iterT
#check @Complexity.Cob.eval_iterT

/-!
### Toward the verifier: replay, coins, word records

`Start/SumCheckReplay.lean`: an accepted sum-check run is determined by the messages it reads
(`Complexity.Qbf.run_out`, `Complexity.Qbf.run_replay`), its history depends only on the points
read so far (`Complexity.Qbf.run_causal`), and two provers that agree on the histories a run can
reach give the same verdict (`Complexity.Qbf.run_congr`).

`Start/CoinDecode.lean`: blocks of random bits decoded to residues mod `p`
(`Complexity.decP`), every residue has at most `2^K/p + 1` preimages, and counting over bits is at
most twice counting over the field when `2·n·p ≤ 2^K` (`Complexity.cntL_blocks_le`).

`Start/ShamirWords.lean`: reading and writing unary fields and records inside one word
(`Complexity.Shamir.fieldAt_fieldsWord`, `Complexity.Shamir.setField_fieldsWord`,
`Complexity.Shamir.fieldsWord_decF`).
-/

#check @Complexity.Qbf.run_out
#check @Complexity.Qbf.run_replay
#check @Complexity.Qbf.run_causal
#check @Complexity.Qbf.run_congr
#check @Complexity.cntL_blocks_le
#check @Complexity.Shamir.fieldAt_fieldsWord
#check @Complexity.Shamir.setField_fieldsWord
#check @Complexity.Shamir.fieldsWord_decF

/-!
### M21: `PSPACE ⊆ IP`

`Start/ShamirReplay.lean`: the verifier machine replays the sum-check protocol on the code of a
formula (`Complexity.Shamir.sim`).  `Start/ShamirVerifier.lean`, `Start/ShamirAsk.lean`: Shamir's
verifier `Complexity.Shamir.shamirV` as five Cobham terms (hence polynomial time), whose verdict
is that of the machine on the transcript (`Complexity.Shamir.accepts_shamirV`,
`Complexity.Shamir.transcript_shamirV`).  `Start/ShamirSoundness.lean`: on a false closed formula
every prover is accepted with probability at most `1/3`
(`Complexity.Shamir.accProb_shamirV_le`).  `Start/ShamirComplete.lean`: on a true closed formula
the honest prover is accepted with probability `1` (`Complexity.Shamir.accProb_shamirV_complete`).
`Start/ShamirIP.lean`: `TQBF ∈ IP` and `PSPACE ⊆ IP`.
-/

#check @Complexity.Shamir.idxStrat
#check @Complexity.Shamir.sim
#check @Complexity.Shamir.shamirV
#check @Complexity.Shamir.accProb_shamirV_le
#check @Complexity.Shamir.accProb_shamirV_complete
#check @Complexity.Shamir.shamirV_promise
#check @Complexity.Shamir.tqbf_in_ip
#check @Complexity.Shamir.pspace_subset_ip

/-!
`Start/BinArith.lean`, `Start/TreeEval.lean`: a sum–max tree presented by Cobham terms, of
polynomial depth and position size, is evaluated in polynomial space by a depth-first traversal
(`Complexity.TreeEval.pspace_of_ctree`).  `Start/IPValue.lean`: the value of the game of a verifier
bounds every prover's acceptance count and is attained by some prover
(`Complexity.IPValue.accCount_le_F`, `Complexity.IPValue.exists_F_le_accCount`).
`Start/IPSpace.lean`: the game tree as a Cobham tree, `IP ⊆ PSPACE` and **Shamir's theorem
`IP = PSPACE`**.
-/

#check @Complexity.TreeEval.pspace_of_ctree
#check @Complexity.IPValue.accCount_le_F
#check @Complexity.IPValue.exists_F_le_accCount
#check @Complexity.IPSpace.rnd_sem
#check @Complexity.IPSpace.ip_subset_pspace
#check @Complexity.IPSpace.ip_eq_pspace
#check @Complexity.ip_eq_pspace

/-!
### M25: Hindley–Milner type inference

`Start/Unification.lean`: Robinson's unification algorithm terminates, returns a most general
unifier (`HM.unify_sound`, `HM.unify_mgu`, `HM.mgu_iff`), and fails only when there is no unifier
(`HM.unify_none`).

`Start/HindleyMilner.lean`: monotypes, schemes, let-generalization and the Damas–Milner typing
judgement, with substitution (`HM.Typing.subst`), weakening (`HM.Typing.weaken`), substitution of
terms (`HM.Typing.substE`) and subject reduction (`HM.Typing.preservation`).

`Start/HMSystemF.lean`: every HM typing is a System F typing of the erased term
(`HM.typing_systemF`).

`Start/HMAlgorithmW.lean`: algorithm W (`HM.W`) is sound (`HM.W_sound`).

`Start/HMPrincipal.lean`: W is complete (`HM.W_complete`), every typable term has a principal
type computed by W (`HM.principal`, `HM.principal_closed`), W fails exactly on the untypable terms
(`HM.W_none_iff`), and typability is decidable (`HM.typable_iff`, `HM.decTypable`).
-/

#check @HM.unify_sound
#check @HM.unify_mgu
#check @HM.unify_none
#check @HM.mgu_iff
#check @HM.Typing.subst
#check @HM.Typing.weaken
#check @HM.Typing.substE
#check @HM.Typing.preservation
#check @HM.typing_systemF
#check @HM.W_sound
#check @HM.W_complete
#check @HM.principal
#check @HM.principal_closed
#check @HM.W_none_iff
#check @HM.typable_iff
#check @HM.decTypable

/-!
## Absorbed from github.com/openai/math: pure type systems (family 245)

The modules `Start/PTS*.lean` other than `Start/PTSLambdaPi.lean` are adapted from
github.com/openai/math (commit adc7f1241, Apache-2.0), directory
`lean/OAI/Computability/TypeSystem`, family 245, paper "Weak and strong normalization in pure
type systems".  The theorem below is theirs, not this library's; see `NOTICE`.

`PureTypeSystem.weak_implies_strong`: for every pure type system (arbitrary sorts, axioms and
rules, annotated abstractions), system-wide weak normalization implies system-wide strong
normalization.

`Start/PTSLambdaPi.lean` (this library's own) places `λΠ` in that framework:
`PureTypeSystem.lambdaPi_systemStronglyNormalizing` is derived from `LambdaPi.Typing.sn`, not
from `weak_implies_strong` (which would be circular, since weak normalization of `λΠ` is only
available as a corollary of strong normalization).
-/

#check @PureTypeSystem.weak_implies_strong
#check @PureTypeSystem.lambdaPi_systemStronglyNormalizing
#check @PureTypeSystem.lambdaPi_systemWeaklyNormalizing
#check @PureTypeSystem.lambdaPi_weak_implies_strong_consistent

/-!
## Comparing degree presentations with github.com/openai/math (family 241)

`Start/OracleDegreeBridge.lean` restates the five definitions of openai/math's
`DegreeRigidity/Model.lean` (their proofs are not absorbed) and shows that their `Degree`, the
quotient of `ℕ → Bool` under Turing reducibility of `oracleFun`, embeds as an order into
mathlib's `TuringDegree` used by this library.
-/

#check @Lambda.Oracle.oracleFunction_eq
#check @Lambda.Oracle.setReduces_iff
#check @Lambda.Oracle.SetDegree.toTuringDegree
#check @Lambda.Oracle.SetDegree.range_toTuringDegree
#check @Lambda.Oracle.SetDegreeRigidity

/-!
## Absorbed from github.com/openai/math: rigidity of the Turing degrees (family 241)

`Start/Rigidity*.lean` (975 modules) are adapted from github.com/openai/math (commit adc7f1241,
Apache-2.0), directory `lean/OAI/Computability/DegreeRigidity`, family 241, paper "Rigidity of the
Turing degrees".  The theorem is theirs: every order automorphism of the Turing degrees of subsets
of `ℕ` is the identity (`TuringRigidity.ManuscriptMain.rigidity : TuringRigidity.MainTheorem`).
`Start/RigidityBridge.lean` (this library's own) identifies their `Degree` with
`Lambda.Oracle.SetDegree` and proves `Lambda.Oracle.SetDegreeRigidity`.
`Start/RigidityArithmeticRepresentation.lean` is an upstream module the main theorem does not
import; it is kept so that the directory is absorbed whole.
-/

#check @TuringRigidity.ManuscriptMain.rigidity
#check @TuringRigidity.MainTheorem
#check @Lambda.Oracle.setDegreeOrderIso
#check @Lambda.Oracle.setDegreeRigidity
#check @TuringRigidity.ManuscriptArithmeticRepresentation.arithmetic_representation

/-! Upstream `DegreeRigidity/` modules that the main theorem imports but whose declarations no
other module mentions by name (registered here so that each module has a compiled entry point). -/

#check @TuringRigidity.BoundedSetTheory.sourceT_arithmetic_persistent_graph
#check @TuringRigidity.AtomicForcing.Atomic
#check @TuringRigidity.FullSetForcing.outputSentence
#check @TuringRigidity.ElementaryModel.definedSet_univ
#check @TuringRigidity.BoundedForcing.extension_boundedSeparation
#check @TuringRigidity.FiniteSupport.codingLocation_iff
#check @TuringRigidity.FullSetForcing.fromInternal
#check @TuringRigidity.RelativeConstructible.generically_persistent_ground_graph_definition
#check @TuringRigidity.FullSetForcing.persistent_extension_one_real_names
#check @TuringRigidity.RelativeConstructible.generic_real_column_realizes
#check @TuringRigidity.InternalCohenBooleanReading.original_name_boolean_intermediate
#check @TuringRigidity.BoundedSetTheory.Formula.numericalGraph
#check @TuringRigidity.RelativeConstructible.Construction.subset_at_level
#check @TuringRigidity.RelativeConstructible.modelRealSentence
#check @TuringRigidity.RelativeConstructible.orderType_certificate_relative
#check @TuringRigidity.OriginalRealGeneratedModel.original_name_hull
#check @TuringRigidity.RelativeConstructible.Construction.ownReals_at_level
#check @TuringRigidity.RelativeConstructible.seedBoundStage_sourceT
#check @TuringRigidity.BoundedSetTheory.parameter_persistent_collapse
#check @TuringRigidity.SameExtensionCommonIdeal.exists_common_ideal_pair
#check @TuringRigidity.SameRealBooleanFilter.generated_agreement
#check @TuringRigidity.ArithmeticTree.Test.nodeCode_mem
#check @TuringRigidity.SetRankCertificate.RankMap
#check @TuringRigidity.ArithmeticTree.generic_presentation_comparison
#check @TuringRigidity.RelativeConstructible.uniform_cohen_definition_symmetric
#check @TuringRigidity.FullSetForcing.checked_mem_iff_all_outer_generic

/-!
## Absorbed from github.com/openai/math: logarithmic space (family 103)

`Start/LogspaceDeterministic.lean` is adapted from github.com/openai/math (commit adc7f1241,
unchanged at commit 3014888), original path `lean/OAI/Computability/Logspace/Deterministic.lean`,
family 103, paper "Exact Derandomization of Logarithmic Space: L = RL = BPL".  It defines the
machine model and the classes `L`, `RL`, `BPL`, and proves `L ⊆ RL` and `L ⊆ BPL`.

`Start/LogspaceAmplification.lean` (this library's own) proves `RL ⊆ BPL` in the same machine
model, by running two copies of an `RL` machine on alternate coin bits.

The remaining 38 upstream modules of `lean/OAI/Computability/Logspace` at commit 3014888
(301488868beec11bfd897168433b0a64f5258559) are absorbed as `Start/Logspace*.lean`; upstream's
`Amplification.lean` became `Start/LogspaceTableAmplification.lean` without its class-level
wrapper, which duplicated `RL_subset_BPL` above.  The terminal module
`Start/LogspaceEquality.lean` (upstream `Equality.lean`) proves the paper's main theorem
`BPL ⊆ L` unconditionally, and hence `L = RL ∧ RL = BPL`, the statement of upstream's comparator
target `ComparatorChallenges/LogspaceEquality.lean`.
-/

#check @ExactDerandomization.L_subset_RL
#check @ExactDerandomization.L_subset_BPL
#check @ExactDerandomization.RL_subset_BPL
#check @ExactDerandomization.Machine.twoTrial_acceptanceProbability
#check @ExactDerandomization.RL_subset_L_of_BPL_subset_L
#check @ExactDerandomization.L_eq_RL_and_L_eq_BPL_of_BPL_subset_L
#check @ExactDerandomization.Table.TM.prob_twice
#check @ExactDerandomization.Umbra.fixed_precision_estimator
#check (ExactDerandomization.BPL_subset_L : ExactDerandomization.BPL ⊆ ExactDerandomization.L)
#check (ExactDerandomization.exact_logarithmic_space_derandomization :
  ExactDerandomization.L = ExactDerandomization.RL ∧
    ExactDerandomization.RL = ExactDerandomization.BPL)

/-!
## Absorbed from github.com/openai/math: the solenoidal recorder machine (family 376)

`Start/Solenoidal*.lean` are adapted from github.com/openai/math (commit adc7f1241, Apache-2.0),
directory `lean/OAI/Computability/SolenoidalRecorder`, family 376, paper "Finite instructions and
solenoidal shear flows".  They are the discrete recorder machine of that paper: it reaches a
terminal configuration exactly when the simulated Turing machine halts, and otherwise runs
forever.  The fluid-dynamical part of the paper is not formalized upstream.
-/

#check @Solenoidal.Recorder.halting_iff
#check @Solenoidal.Recorder.nonhalting_execution

/-!
## Absorbed from github.com/openai/math: generalized star height (family 134)

`Start/StarHeight*.lean` are adapted from github.com/openai/math (commit adc7f1241, Apache-2.0),
directory `lean/OAI/Computability/StarHeight`, family 134, paper "Finite monoid computations and a
uniform generalized star height bound".  The theorem is theirs: over a finite alphabet, every
regular language (mathlib's `Language.IsRegular`) is denoted by an extended regular expression
(with complement) of star height at most three.
-/

#check @GeneralizedStarHeight.main

/-!
## Absorbed from github.com/openai/math: Weisfeiler–Leman time lower bound (family 133)

`Start/WL*.lean` are adapted from github.com/openai/math (commit adc7f1241, Apache-2.0),
directory `lean/OAI/Computability/WeisfeilerLeman`, family 133 (the paper is not part of the
snapshot we received).  The theorem is theirs: there are `c > 0` and `k₀` such that for every
`k ≥ k₀`, every Turing machine or word RAM deciding `k`-dimensional Weisfeiler–Leman equivalence
on the stated input class needs worst-case time at least `n ^ (c k)` for large `n`.
-/

#check @WLTime.unconditional_time_lower_bound
#check @WLTime.MainClaim

/-!
## Absorbed from github.com/openai/math: a depth-three circuit lower bound (family 112)

`Start/DepthThree*.lean` are adapted from github.com/openai/math (commit adc7f1241, Apache-2.0),
directory `lean/OAI/Computability/DepthThree`, family 112, paper "Beyond the square-root exponent
for depth-three Boolean circuits".  The theorem is theirs: there is a language decided by a finite
multi-tape Turing machine in polynomial time such that, for every `A > 0` and all large `n`, every
unbounded fan-in OR-of-AND-of-OR circuit computing its `n`-bit slice has more than
`2 ^ (A √n)` gates.  The circuit and machine models are upstream's own (`Circuit3`,
`FiniteMultiTapeMachine`); they are not yet connected to `Start/PolyCircuit.lean` or
`Start/UniformCircuit.lean`.
-/

#check @DepthThreeLowerBound.exists_polynomial_time_language_depth_three_lower_bound

/-! Upstream auxiliary modules of `DepthThree/` that the main theorem does not import (kept so
that the directory is absorbed whole): compilation of counted `TM1` deciders to finite machines,
tape-scan programs, an interpolation identity, and a tape-word lemma
(`Start/DepthThreeTapeWord.lean`). -/

#check @DepthThreeLowerBound.MachineCompilation.polynomialTimeDecider_of_counted_TM1
#check @DepthThreeLowerBound.TapeProgram.runs_scan_mark
#check @DepthThreeLowerBound.Interpolation.finiteAvg_encoded_acceptEval_finset
#check @DepthThreeLowerBound.TapeWord.move_right_iterate_mk₂_append

/-!
## M23: the lambda cube, System F elaboration and Hurkens' paradox (this library's own)

Built on the pure type system framework absorbed from openai/math (`Start/PTSBasic.lean` and
friends).  `Start/PTSCube.lean` defines the eight corners of the cube as one family
`cubeSpec : CubeFeatures → Specification Srt`, proves the inclusions induced by adding product
rules, and identifies the library's `λΠ` with the `λP` corner.  `Start/PTSSystemFElab.lean`
elaborates Curry-style System F derivations into annotated `systemF`-corner derivations with an
erasure theorem.  `Start/PTSHurkens.lean` defines System U⁻, checks Hurkens' term against
`ΠA:∗. A` with a verified inference procedure (`Start/PTSCheck.lean`), and derives that U⁻ is
inconsistent and neither weakly nor strongly normalizing.
-/

#check @PureTypeSystem.cube_inclusion
#check @PureTypeSystem.lambdaPiSpec_eq_cube
#check @PureTypeSystem.cube_lambdaP_toTyping
#check @PureTypeSystem.cube_lambdaArrow_sn
#check @PureTypeSystem.FElab.elaborate
#check @PureTypeSystem.FElab.elaborate_ctx
#check @PureTypeSystem.Check.infer_sound
#check @PureTypeSystem.no_normal_closed_bot
#check @PureTypeSystem.Hurkens.hurkens_typed
#check @PureTypeSystem.Hurkens.uMinus_inconsistent
#check @PureTypeSystem.Hurkens.uMinus_not_wn
#check @PureTypeSystem.Hurkens.uMinus_not_sn

/-!
## M27: host logarithmic space inside the upstream class `L` (this library's own)

`Start/SpaceToLogspace*.lean` compile a deterministic well-formed offline machine of
`Start/SpaceMachine.lean` (one-sided binary work tape, one input head, acceptance by passing
through an accepting state, possibly looping) into a machine of the absorbed
`Start/LogspaceDeterministic.lean` model that always halts: work tape `0` copies the host tape,
work tape `1` marks the origin, input head `0` follows the host head, and `k` further input heads
form an odometer clock in base `n + 2` that uses no work cells.  The clock length
`clockLen Q a = Q (a+1)² 2^a + a + 3` exceeds the number of host configurations, so expiry of the
clock proves that the host never accepts.
-/

#check @Complexity.Space.ToLogspace.compile
#check @Complexity.Space.ToLogspace.compile_decides
#check @Complexity.Space.ToLogspace.compile_spaceThrough
#check @Complexity.Space.ToLogspace.cfgBound_le_clock
#check @Complexity.Space.ToLogspace.logspace_subset_L
#check @Complexity.Space.ToLogspace.logspace_subset_RL
#check @Complexity.Space.ToLogspace.logspace_subset_BPL

/-!
The converse direction, `L ⊆ LOGSPACE`, is in progress.  Its building blocks so far:
binary counters in bijective base two on the track layout (`Start/SpaceProgCounter.lean`),
finite dispatch on unary control states and read symbols (`Start/SpaceProgDispatch.lean`), a
two-sided work tape in a window held in two registers (`Start/LogspaceToSpaceTape.lean`), the
register-file encoding of an upstream configuration (`Start/LogspaceToSpace.lean`), and the tape
programs for the phases of one simulated transition (`Start/LogspaceToSpaceStep.lean`).
-/

#check @Complexity.Space.FromLogspace.runs_setState
#check @Complexity.Space.FromLogspace.runs_setFlags
#check @Complexity.Space.FromLogspace.runs_tapesOp
#check @Complexity.Space.FromLogspace.runs_headsOp

/-!
## M27: the converse `L ⊆ LOGSPACE`, and host `LOGSPACE = L = RL = BPL` (this library's own)

`Start/LogspaceToSpaceTransition.lean` assembles one full upstream transition as a tape program
(`stepProg`): a finite dispatch tree on the unary state, the symbols under the input heads (read
through counted seeks of the host input head) and the bits under the work heads, whose leaves run
the four phases of the transition found in the finite table.  `Start/LogspaceToSpaceInit.lean`
builds the initial register file from the blank tape, with the window radius
`winR c₀ n = c₀ (⌊log₂ (n + 1)⌋ + 1) = c₀ ⌈log₂ (n + 2)⌉`.  `Start/LogspaceToSpaceCompile.lean`
compiles a `LogSpace` decider into a well-formed deterministic host machine (a `loop` of the two
programs), proves acceptance preservation and an explicit bound on every reachable host
configuration, and concludes `L ⊆ LOGSPACE`.  `Start/LogspaceTransferEquiv.lean` states the three
equivalences.
-/

#check @Complexity.Space.FromLogspace.runs_stepProg
#check @Complexity.Space.FromLogspace.runs_stepProg_det
#check @Complexity.Space.FromLogspace.runs_initProg
#check @Complexity.Space.FromLogspace.winR_eq_clog
#check @Complexity.Space.FromLogspace.compile
#check @Complexity.Space.FromLogspace.compile_wellFormed
#check @Complexity.Space.FromLogspace.compile_deterministic
#check @Complexity.Space.FromLogspace.compile_accepts_iff
#check @Complexity.Space.FromLogspace.compile_spaceBoundedOn
#check @Complexity.Space.FromLogspace.spaceB_le
#check @Complexity.Space.FromLogspace.spaceB_le_log
#check @Complexity.Space.FromLogspace.logspace_of_L
#check @Complexity.Space.mem_L_iff_logspace
#check @Complexity.Space.mem_RL_iff_logspace
#check @Complexity.Space.mem_BPL_iff_logspace

/-!
## M23: the library's `λΠ` embeds in the `λP` corner; kinds and constructors of `F^ω`

`Start/PTSLambdaPiEmbed.lean` translates the `λΠ` syntax into the framework syntax (`ofTm`,
inverse to `toTm`) and every `λΠ` derivation in a well-formed context into a derivation of the
`λP` corner.  `Start/PTSFOmegaKinds.lean` classifies the `systemFOmega`-legal kinds (`IsKind`) and
type constructors (`IsConstr`); strong normalization of `F^ω` is not proved.
-/

#check @PureTypeSystem.toTm_ofTm
#check @PureTypeSystem.ofTm_toTm
#check @PureTypeSystem.ofTm_subst
#check @PureTypeSystem.conv_ofTm
#check @PureTypeSystem.typing_ofTm
#check @PureTypeSystem.wf_ofTm
#check @PureTypeSystem.hasType_iff_typing
#check @PureTypeSystem.hasType_box_iff_isKind
#check @PureTypeSystem.isConstr_of_hasType
#check @PureTypeSystem.systemFOmega_constr

/-!
## M23: strong normalization of the calculus of constructions (this library's own)

`Start/CoCModel.lean` and `Start/CoCSN.lean` follow Geuvers' saturated-set model: kinds are
interpreted through their skeletons, constructors ignore object arguments, and kinds, types and
`□` are interpreted by saturated sets for the PTS's own `Beta`.  The fundamental lemma covers
every legal expression, kinds and constructors included.  Every corner, `systemFOmega` among
them, follows by `cube_sn_mono`; consistency follows with `no_normal_closed_bot`.
-/

#check @PureTypeSystem.CoC.type_unique
#check @PureTypeSystem.CoC.classify
#check @PureTypeSystem.CoC.cl_beta
#check @PureTypeSystem.CoC.cl_subst
#check @PureTypeSystem.CoC.interp_subst
#check @PureTypeSystem.CoC.interp_conv
#check @PureTypeSystem.CoC.fundamental
#check @PureTypeSystem.coc_stronglyNormalizing
#check @PureTypeSystem.cube_stronglyNormalizing
#check @PureTypeSystem.systemFOmega_stronglyNormalizing
#check @PureTypeSystem.coc_consistent

/-!
## M19: description-cost audit of `kolm` and `kolmCond` (this library's own)

`Start/KolmogorovCount.lean` compares the raw syntax size used by `kolm` with an explicit
prefix-free binary code (`size t ≤ |sizeBits t| ≤ 2 size t`) and proves the counting facts that hold
for the actual measure: at most `4^m` terms of size `≤ m`, hence at most `4^m` numbers of
(conditional) complexity `≤ m`, and an incompressible number below `4^m + 1`.
-/

#check @Lambda.sizeBits_append_inj
#check @Lambda.size_le_length_sizeBits
#check @Lambda.length_sizeBits_le
#check @Lambda.card_size_le
#check @Lambda.card_kolm_le
#check @Lambda.card_kolmCond_le
#check @Lambda.exists_le_four_pow_kolm_gt
#check @Lambda.exists_le_four_pow_kolmCond_gt
#check @Lambda.kolm_le_kolmBits
#check @Lambda.kolmBits_le_two_mul_kolm

/-!
`Start/KolmogorovCountLower.lean` (task `M19-TERM-COUNT-LOWER`) proves exponential lower bounds
with explicit bases: at least `termCount n` terms have size exactly `n` (an exact recursion
evaluated in the kernel), supermultiplicativity `(#size = s)^j ≤ #(size ≤ (s+1) j + 1)`, hence at
least `3^m` terms of size `≤ m` for `m ≥ 3334`; and at least `2^j` numbers of complexity
`≤ 3 + 55 j`, i.e. `2^m ≤ (#{s | kolm s ≤ m})^110` for `m ≥ 114`.
-/

#check @Lambda.termCount_succ
#check @Lambda.termCount_le_card
#check @Lambda.card_size_eq_pow_le
#check @Lambda.three_pow_le_card_size_le
#check @Lambda.two_pow_le_card_kolm_le
#check @Lambda.two_pow_le_card_kolm_le_pow

/-!
## M25: call-by-value and the CEK machine (this library's own)

`Start/CbvMachine.lean` defines Plotkin's call-by-value reduction (values are abstractions and
variables; left-to-right), proves it deterministic and a sub-relation of β, and implements it by a
CEK machine reusing the closures of the Krivine machine.  The simulation goes both ways: every β
transition is one call-by-value step of the decoded term and the administrative transitions do
not change it, final states decode to normal forms, and whenever the decoded term reaches a
normal form in `k` steps the machine halts on it after exactly `k` β transitions.
-/

#check @Lambda.cbvstep_deterministic
#check @Lambda.cbvstep_imp_step
#check @CEK.Trans.decode_eq
#check @CEK.Trans.decode_cbvstep
#check @CEK.Run.decode_cbvIn
#check @CEK.IsFinal.cbvNormal_decode
#check @CEK.eval_sound
#check @CEK.exists_final_of_cbvIn
#check @CEK.eval_complete

/-!
`Start/CbvCost.lean` bounds the overhead of the CEK machine: a run from `t` with `b` β
transitions has at most `b + 3 |t| (b + 1)` transitions, by a potential argument on the
administrative transitions, the codes met in a run never exceeding the size of `t`.
-/

#check @CEK.run_length_le
#check @CEK.run_length_le_of_cbvIn

/-!
## M27: randomized logarithmic space on the host machine (this library's own)

`Start/SpaceRandomized.lean` defines fair-coin host machines (at most two instructions in every
situation, each taken with probability `1/2`), the probability `acceptWithin` of reaching an
accepting state within a clock, and the classes `HostRL` and `HostBPL`, using nothing from
`Start/Logspace*.lean`.  `Start/RandSpaceToUpstream*.lean` compile a fair-coin host machine into an
upstream probabilistic machine that reads its coin exactly at the steps resolving a host branching,
with the exact equation `(rcompile M).acceptanceProbability x t = M.acceptWithin x T init` for
`t ≥ 2 T + 2`.
-/

#check @Complexity.Space.HostRL
#check @Complexity.Space.HostBPL
#check @ExactDerandomization.Machine.acceptanceProbability_eq_probFrom
#check @Complexity.Space.RandToLogspace.rcompile_acceptanceProbability
#check @Complexity.Space.RandToLogspace.rcompile_haltsBy
#check @Complexity.Space.RandToLogspace.rcompile_logSpace
#check @Complexity.Space.RandToLogspace.hostRL_subset_RL
#check @Complexity.Space.RandToLogspace.hostBPL_subset_BPL

/-!
In the other direction, `Start/RandUpstreamToSpace*.lean` extend the upstream-to-host compiler
with one fair branching per simulated upstream step and a halting rejecting state for output
`false`; the exact equation is
`(rcompile M c₀).acceptWithin x (timeB M c₀ |x|) init = M.acceptanceProbability x t₀`, the run
length bound coming from counting configurations.  Neither direction imports
`Start/LogspaceEquality.lean`; the corollaries `hostRL_iff_logspace` and `hostBPL_iff_logspace`
(`Start/SpaceRandomizedLogspace.lean`) then use `mem_RL_iff_logspace` and `mem_BPL_iff_logspace`.
-/

#check @Complexity.Space.Machine.runsWithin_cfgBound
#check @Complexity.Space.RandFromLogspace.rcompile_acceptWithin
#check @Complexity.Space.RandFromLogspace.RL_subset_hostRL
#check @Complexity.Space.RandFromLogspace.BPL_subset_hostBPL
#check @Complexity.Space.hostRL_iff
#check @Complexity.Space.hostBPL_iff
#check @Complexity.Space.hostRL_iff_logspace
#check @Complexity.Space.hostBPL_iff_logspace

/-!
## Generalized star height two from a single split (M28)

`Start/StarHeightSingleSplit.lean` defines `SingleSplit T` for a morphism `T` from the free monoid
into a finite monoid: one prefix code `E` of height at most one with remainder fibers of height at
most one, deterministic updates with tests of height at most one that are `SplitSound` on `E` and
`SplitAvailable` on every episode of `E` (no skipped class), and every fiber of `T` on `E∗` a finite
union of intersections of two graph languages.  One application of `split_height` (with no
skipped episodes) then gives height two: `height_two_of_singleSplit`, and, if every morphism
admits a single split, `main_two_of_singleSplit`.

`Start/StarHeightCommutative.lean` proves `SingleSplit T` for every morphism into a finite
commutative monoid (via `singleSplit_of_fiber_height`, the first-return code to `1`), hence height
at most two (`height_two_of_comm`); it also proves the stronger height-one bound
`height_one_of_comm`, which is classical.  `GeneralizedStarHeight.main_two` is not proved.
-/

#check @GeneralizedStarHeight.SingleSplit
#check @GeneralizedStarHeight.single_split_graph_height
#check @GeneralizedStarHeight.height_two_of_singleSplit
#check @GeneralizedStarHeight.main_two_of_singleSplit
#check @GeneralizedStarHeight.singleSplit_of_fiber_height
#check @GeneralizedStarHeight.fiber_height_one_of_comm
#check @GeneralizedStarHeight.height_one_of_comm
#check @GeneralizedStarHeight.singleSplit_of_comm
#check @GeneralizedStarHeight.height_two_of_comm
#check @GeneralizedStarHeight.comm_class_nontrivial_subgroup

/-!
## Polynomial-time multi-tape machines decide languages in Cobham's `P` (M27)

`Start/MultiTapeCobham.lean` encodes a configuration of upstream's `FiniteMultiTapeMachine`
(`Start/DepthThreeModel.lean`) as a word, computes one step by a Cobham term (`stepTerm`, via the
finite-state macro transducers of `Start/MacroTransducer.lean`, `Start/CobhamMacro.lean` and
`Start/MultiTapeMacro.lean`), iterates it `a · (n + 1)^k` times (`eval_decider`), and concludes
`inP_of_multiTapeHaltsIn`: a language decided within a polynomial number of steps is in `InP`.

## The depth-three lower bound in the host theory (M27)

`Start/DepthThreeHost.lean` translates every `Σ₃` host circuit (`ACCirc.IsSigma3`) on `n` inputs
into an upstream `Circuit3` computing the same function with at most `2 · size + 1` gates, and
places upstream's hard language in host `P`: `depthThree_lower_bound_host`.

## Decidable type checking for the calculus of constructions (M23)

`Start/PTSNormalize.lean` defines `normalize` by well-founded recursion on strong normalization
and decides conversion of strongly normalizing expressions; `Start/CoCInfer.lean` gives a type
inference algorithm for every corner of the cube and decides typability, typing and context
validity.
-/

#check @Complexity.MultiTapeCobham.eval_stepTerm
#check @Complexity.MultiTapeCobham.eval_decider
#check @Complexity.MultiTapeCobham.inP_of_multiTapeHaltsIn
#check @Complexity.ACCirc.IsSigma3
#check @Complexity.DepthThreeHost.toCircuit3_eval
#check @Complexity.DepthThreeHost.toCircuit3_gateCount
#check @Complexity.DepthThreeHost.depthThree_lower_bound_host
#check @PureTypeSystem.normalize
#check @PureTypeSystem.normalize_spec
#check @PureTypeSystem.converts_iff_normalize_eq
#check @PureTypeSystem.decConverts
#check @PureTypeSystem.CoCInfer.infer
#check @PureTypeSystem.CoCInfer.decidableTypable
#check @PureTypeSystem.CoCInfer.decidableTyping
#check @PureTypeSystem.CoCInfer.decidableWf
#check @PureTypeSystem.CoCInfer.coc_decidableTyping

/-! ## Expansion postponement for pure type systems (M29)

`Start/PTSExpansion.lean` defines the reduction-only typing judgement `HasTypeR` and
`ExpansionPostponement` (TLCA open problem 23), proves soundness (`HasTypeR.toHasType`), the
substitution and generation lemmas of `HasTypeR`, and, for every specification, the equivalence
of expansion postponement with closure of `HasTypeR` under reduction of sort-typed subjects.
Poll's theorem for normalizing systems is not proved; see `docs/goal/evidence/M29-EP.md`.

## The single split from the first-return code (M28)

`Start/StarHeightGroups.lean` proves `singleSplit_of_firstReturn`: height one of the first-return
code to `1` and of the remainder fibers gives `SingleSplit T`, hence height two.
-/

#check @PureTypeSystem.HasTypeR
#check @PureTypeSystem.ExpansionPostponement
#check @PureTypeSystem.HasTypeR.toHasType
#check @PureTypeSystem.HasTypeR.subst
#check @PureTypeSystem.HasTypeR.generation_lam
#check @PureTypeSystem.SortedSubjectReductionR
#check @PureTypeSystem.expansionPostponement_of_sortedSubjectReductionR
#check @PureTypeSystem.expansionPostponement_iff_sortedSubjectReductionR
#check @GeneralizedStarHeight.singleSplit_of_firstReturn
#check @GeneralizedStarHeight.firstReturn_height_of_fiber_one
#check @GeneralizedStarHeight.height_two_of_firstReturn

/-! ## Expansion postponement: stratified systems, a system beyond Poll, and Poll's theorem (M29)

`Start/PTSExpansionLevels.lean` proves expansion postponement for every stratified specification
(bounded sort levels, axioms one level up, no product with codomain above its domain), with no
normalization hypothesis; System U⁻ and the non-dependent cube corners are stratified.
`Start/PTSExpansionBeyondPoll.lean` gives the stratified, non-functional, non-normalizing
specification `W`, in which a well-typed closed type has no normal form, and proves expansion
postponement for it.  `Start/PTSExpansionPoll.lean` reduces Poll's theorem, for weakly normalizing
specifications, to `ProductNormalizationR`.
-/

#check @PureTypeSystem.Stratification
#check @PureTypeSystem.Stratification.level_unique
#check @PureTypeSystem.Stratification.conv_level
#check @PureTypeSystem.Stratification.core
#check @PureTypeSystem.expansionPostponement_of_stratification
#check @PureTypeSystem.Hurkens.uMinus_stratified
#check @PureTypeSystem.cube_expansionPostponement
#check @PureTypeSystem.cube_not_stratified
#check @PureTypeSystem.lambdaStar_not_stratified
#check @PureTypeSystem.BeyondPoll.W
#check @PureTypeSystem.BeyondPoll.W_stratified
#check @PureTypeSystem.BeyondPoll.W_not_functional
#check @PureTypeSystem.BeyondPoll.W_hurkens_typed
#check @PureTypeSystem.BeyondPoll.W_not_wn
#check @PureTypeSystem.BeyondPoll.W_closed_normal_not_o
#check @PureTypeSystem.BeyondPoll.W_type_not_wn
#check @PureTypeSystem.BeyondPoll.W_typed_type_not_wn
#check @PureTypeSystem.BeyondPoll.W_expansionPostponement
#check @PureTypeSystem.BeyondPoll.W_in_class
#check @PureTypeSystem.BeyondPoll.Wdep_not_stratified
#check @PureTypeSystem.BeyondPoll.Wdep_not_wn
#check @PureTypeSystem.ProductNormalizationR
#check @PureTypeSystem.expansionPostponement_iff_productNormalizationR
#check @PureTypeSystem.expansionPostponement_of_productNormalizationR_sn

/-! ## Håstad's switching lemma by Razborov's encoding (M22)

`Start/SwitchingLemma.lean` counts restrictions: Razborov's encoding is an injection from the bad
restrictions with `ℓ` free variables into restrictions with `ℓ - s` free variables paired with
code words of length `s` (`card_bad_le`), and for `2ℓ ≤ n` the fraction of bad restrictions is
at most `(16 k ℓ / n)^s` (`switching_lemma`).
-/

#check @Complexity.Switching.cdt_computes
#check @Complexity.Switching.encode_injOn
#check @Complexity.Switching.encode_mem
#check @Complexity.Switching.card_bad_le
#check @Complexity.Switching.card_R
#check @Complexity.Switching.switching_lemma

/-! ## Parity is not in `AC⁰` (M22)

`Start/ParityNotAC0.lean`: the switching lemma relative to a restriction, applied round by round
to a circuit in negation normal form; a small-width DNF cannot compute parity on more free
variables than its width.
-/

#check @Complexity.Switching.card_RR
#check @Complexity.Switching.switching_rel
#check @Complexity.Parity.round
#check @Complexity.Parity.dnf_not_parity
#check @Complexity.Parity
#check @Complexity.parity_depth_le_one
#check @Complexity.parity_circuit_bound
#check @Complexity.parity_log_size_lower_bound
#check @Complexity.parity_size_lower_bound
#check @Complexity.parity_not_AC0

/-! ## Completeness of Pollack's syntax-directed type checking (M29)

`Start/PTSSyntaxDirected.lean` defines Pollack's syntax-directed system `HasTypeSD` (Poll 1998,
Definition 14, de Bruijn form), proves it sound (`HasTypeSD.toHasType`), and proves it complete
for every functional specification with a `Stratification` (`sd_complete_of_stratification`),
with no normalization hypothesis.  Ingredients: standardization (`Reduces.stdRed`,
`Converts.whReduces_pi`) and uniqueness of types for functional specifications
(`HasType.type_unique_of_functional`).
-/

#check @PureTypeSystem.WhBeta
#check @PureTypeSystem.WhReduces
#check @PureTypeSystem.Functional
#check @PureTypeSystem.HasTypeSD
#check @PureTypeSystem.HasTypeSD.toHasType
#check @PureTypeSystem.Reduces.stdRed
#check @PureTypeSystem.Converts.whReduces_pi
#check @PureTypeSystem.HasType.type_unique_of_functional
#check @PureTypeSystem.Stratification.sd_core
#check @PureTypeSystem.sd_complete_of_stratification
#check @PureTypeSystem.Hurkens.uMinus_sd_complete
#check @PureTypeSystem.cube_sd_complete
#check @PureTypeSystem.BeyondPoll.W0_functional
#check @PureTypeSystem.BeyondPoll.W0_stratified
#check @PureTypeSystem.BeyondPoll.W0_type_not_wn
#check @PureTypeSystem.BeyondPoll.W0_in_class
#check @PureTypeSystem.BeyondPoll.W0_sd_complete

/-! ## Levels without a bound (M29-EP-LOCAL)

`Start/PTSExpansionLocal.lean` removes the bound on the levels: for every level assignment
`level : S → ℕ` with axioms going up one level and rules `(s₁, s₂, s₃)` with
`level s₃ = level s₂ ≤ level s₁`, expansion postponement holds
(`expansionPostponement_of_levels`), and for functional specifications Pollack's syntax-directed
system is complete (`sd_complete_of_levels`).  Poll's Open Problem 6 (weak subject reduction and
correctness of types for the reduction-only system) holds for every specification with expansion
postponement.  `NatHierarchy.natHier` is an infinite example with no `Stratification`.
-/

#check @PureTypeSystem.HasTypeR.monotone
#check @PureTypeSystem.HasTypeSD.monotone
#check @PureTypeSystem.Functional.restrict
#check @PureTypeSystem.levelsStratification
#check @PureTypeSystem.expansionPostponement_of_levels
#check @PureTypeSystem.sd_complete_of_levels
#check @PureTypeSystem.HasTypeR.weak_subject_reduction
#check @PureTypeSystem.HasTypeR.correctness_of_types
#check @PureTypeSystem.NatHierarchy.natHier
#check @PureTypeSystem.NatHierarchy.natHier_not_stratified
#check @PureTypeSystem.NatHierarchy.natHier_expansionPostponement
#check @PureTypeSystem.NatHierarchy.natHier_sd_complete
#check @PureTypeSystem.NatHierarchy.natHier_weak_subject_reduction
#check @PureTypeSystem.NatHierarchy.natHier_correctness_of_types

/-! ## Functionality is necessary for syntax-directed completeness (M29-SD-FUNCTIONAL)

`Start/PTSSyntaxDirectedFunctional.lean` gives a stratified, non-functional specification `F`
with five sorts and a derivable judgement that has no syntax-directed type.  Since `F` is
stratified it has expansion postponement, so expansion postponement does not imply completeness
of `HasTypeSD`.
-/

#check @PureTypeSystem.HasTypeSD.sort_inv
#check @PureTypeSystem.NonFunctional.F
#check @PureTypeSystem.NonFunctional.F_stratified
#check @PureTypeSystem.NonFunctional.F_not_functional
#check @PureTypeSystem.NonFunctional.F_hasType
#check @PureTypeSystem.NonFunctional.F_hasTypeR
#check @PureTypeSystem.NonFunctional.F_not_sd
#check @PureTypeSystem.NonFunctional.sd_incomplete_stratified
#check @PureTypeSystem.NonFunctional.sd_complete_not_of_expansionPostponement

/-! ## The dependent corners of the cube: reduction to one lemma (M29-EP-CUBE)

`Start/PTSExpansionCube.lean`: for every corner of the cube, expansion postponement is equivalent
to product normalization (strong normalization is used in the abstraction case only).  The
dependent corners remain open; the first missing lemma is
`ProductNormalizationR (cubeSpec lambdaP)`.
-/

#check @PureTypeSystem.cube_expansionPostponement_iff_productNormalizationR
#check @PureTypeSystem.cube_expansionPostponement_of_productNormalizationR
#check @PureTypeSystem.cube_productNormalizationR

/-! ## A short index code (M19-INDEX-CODE-RATE)

`Start/KolmogorovIndexCode.lean`: binding the two digit realizers once makes each bit cost at most
`3`, so every `i < N` has `kolm i ≤ 3 log₂ N + 100`; no rate below `1/2` per bit is possible.
-/

#check @Lambda.binProg_isProgramFor
#check @Lambda.size_binProg_le
#check @Lambda.kolm_le_of_lt_two_pow_index
#check @Lambda.kolm_le_three_log
#check @Lambda.kolm_index_rate_lower

/-! ## The pigeonhole principle needs exponential resolution refutations (M22-HAKEN-PHP)

`Start/ResolutionPHP.lean`: `PHP(n+1, n)` is unsatisfiable, and every refutation of it (in the
tree-shaped derivations of `Start/Resolution.lean`) has at least `2^n` nodes, by the
Prover–Delayer argument.
-/

#check @Complexity.Sat.PHP.php
#check @Complexity.Sat.PHP.php_unsat
#check @Complexity.Sat.PHP.size_ge_of_falsifies
#check @Complexity.Sat.PHP.php_refutation_size
#check @Complexity.Sat.PHP.haken_php

/-! ## Identity types for categories with attributes (M23-ID-TYPES)

`Start/CwaId.lean`: an identity-type structure on a category with attributes (formation over
`Γ.A.A⁺`, reflexivity over the diagonal, `J` with its computation rule, all stable under
substitution), UIP as a property of such a structure, and the families model as an instance
satisfying UIP.
-/

#check @Cwa.IdStruct
#check @Cwa.IdStruct.UIP
#check @CwaType.idStruct
#check @CwaType.idStruct_UIP

/-! ## Expansion postponement for λP (M29-EP-CUBE)

`Start/PTSExpansionLambdaP.lean`: a canonical typing judgement `HasTypeNR` (normal subjects, types
and contexts; no conversion rule), hereditary substitution by induction on the erasure of the
substituted variable's type to a simple type, normalization of `HasTypeR` derivations for λP, and
expansion postponement for λP.
-/

#check @PureTypeSystem.HasTypeNR.toHasTypeR
#check @PureTypeSystem.HasTypeNR.hsubst
#check @PureTypeSystem.HasTypeR.normalizeNR
#check @PureTypeSystem.HasTypeR.ctx_expand
#check @PureTypeSystem.lambdaP_productNormalizationR
#check @PureTypeSystem.lambdaP_expansionPostponement

/-! ## Generalized star height two for groups with an abelian normal subgroup of index 3
(M28-STARHEIGHT-TWO-GROUPS)

`Start/StarHeightResetCount.lean`: counting, modulo `m`, the positions at which a reset automaton
reads a given letter in a given state, at height one.  `Start/StarHeightIndexThree.lean`: counting
blocks of a prefix code modulo `m` at height two, the telescoping of block values in `N`, and
height at most two for every language recognized by a finite group with an abelian normal subgroup
of index 3; the corollary for `A₄`.
-/

#check @GeneralizedStarHeight.rcountMod_height
#check @GeneralizedStarHeight.bmod_height
#check @GeneralizedStarHeight.kstar_firstReturn_group
#check @GeneralizedStarHeight.block_value
#check @GeneralizedStarHeight.height_two_of_abelian_index_three
#check @GeneralizedStarHeight.height_two_alternatingGroup_four

/-! ## DAG-like resolution (M22-HAKEN-PHP-DAG)

`Start/ResolutionDag.lean`: DAG-like resolution refutations (lists of clauses, each initial or a
resolvent of two earlier ones, ending with the empty clause), their soundness, and the listing of
a tree-like refutation as a DAG-like refutation of the same size.
-/

#check @Complexity.Sat.DagDeriv
#check @Complexity.Sat.DagRefutation
#check @Complexity.Sat.DagRefutation.unsat
#check @Complexity.isDagStep_iff
#check @Complexity.dagDerivB_rev_iff
#check @Complexity.isDagRefutation_iff
#check @Complexity.isDagRefutation_iff_unsat
#check @Complexity.proofOf
#check @Complexity.checkProof
#check @Complexity.checkProof_mem
#check @Complexity.checkProof_image
#check @Complexity.checkProof_of_dagRefutation
#check @Complexity.mem_dagDeriv
#check @Complexity.length_encLit_le
#check @Complexity.length_encCnf_le
#check @Complexity.Sat.Refutation.toDag_size
#check @Complexity.Sat.Refutation.exists_dag_size_le

/-! ## Generalized star height one for an abelian normal subgroup of prime index
(M28-STARHEIGHT-ONE-PURE)

`Start/StarHeightClosure.lean`: letter quotients, reversal and inverse alphabetic morphisms do not
increase generalized star height.  `Start/StarHeightTransfer.lean`: the Transfer Lemma (Pin,
Straubing and Thérien 1992, Lemma 6.1) and star-freeness of `t∗` for primitive `t`.
`Start/StarHeightPrimeCount.lean`: counting the letters read in a given state of a cyclic counter of
prime order, at height one.  `Start/StarHeightPrimeIndex.lean`: height one when every letter lies in
`N` or in one coset `gN`; corollaries for index two, dicyclic and dihedral groups, and `A₄` with
letters in `V ∪ σV`.
-/

#check @GeneralizedStarHeight.HasHeightAtMost.leftQuot
#check @GeneralizedStarHeight.HasHeightAtMost.rightQuot
#check @GeneralizedStarHeight.HasHeightAtMost.invAlph
#check @GeneralizedStarHeight.transfer_height_one
#check @GeneralizedStarHeight.kstar_singleton_starFree
#check @GeneralizedStarHeight.primitive_of_prime_length
#check @GeneralizedStarHeight.pcount_height_one
#check @GeneralizedStarHeight.height_one_of_prime_index_pure
#check @GeneralizedStarHeight.height_one_of_abelian_index_two
#check @GeneralizedStarHeight.height_one_quaternionGroup_three
#check @GeneralizedStarHeight.height_one_dihedralGroup
#check @GeneralizedStarHeight.height_one_alternatingGroup_four_pure

/-! ## Reducing `A₄` to one three-letter language (M28-STARHEIGHT-ONE-A4)

`Start/StarHeightA4Core.lean`: if `coreLang k 2` (alphabet `Fin 3`, letters `0`, `1` add `1` and
letter `2` adds `2` to a state in `ZMod 3`; the number of positions reading `0` in state `0` is `k`
mod `2`) has height at most one for `k < 2`, then every language recognized by `A₄` has height at
most one.  The general form: any finite group with a normal subgroup of index three and exponent
two.
-/

#check @GeneralizedStarHeight.coreLang
#check @GeneralizedStarHeight.zcount_height_one_of_core
#check @GeneralizedStarHeight.height_one_of_index_three_exponent_two_of_core
#check @GeneralizedStarHeight.height_one_alternatingGroup_four_of_core

/-! ## Haken's theorem for DAG-like resolution (M22-HAKEN-PHP-DAG)

`Start/ResolutionPHPWidth.lean`: critical assignments, the complexity measure and the Beame–Pitassi
monotone width bound.  `Start/ResolutionPHPDag.lean`: the measure relative to a partial matching,
the greedy restriction, and the exponential lower bound.
-/

#check @Complexity.Sat.PHP.dag_exists_wide_monotone
#check @Complexity.Sat.PHP.php_dag_size

/-! ## Toward expansion postponement for λPω̲ (M29-EP-CUBE-REST)

`Start/PTSExpansionLambdaPOmegaBar.lean`: classification of legal terms of the cube into kinds,
constructors and objects, and the kind erasure with its invariance under substitution (the measure
of constructor-level hereditary substitution).  Expansion postponement for λPω̲ is not proved.
-/

#check @PureTypeSystem.cube_classification
#check @PureTypeSystem.Expr.eraseK_subst

/-! ## An abelian normal subgroup adds at most one to generalized star height
(M28-STARHEIGHT-WREATH-STEP)

`Start/StarHeightWreathStep.lean`: the wreath product step, and height at most two for every finite
group with abelian commutator subgroup.
-/

#check @GeneralizedStarHeight.height_succ_of_abelian_normal
#check @GeneralizedStarHeight.height_two_of_commutator_abelian

/-! ## Nondeterministic tape programs (M22-NONDET-PROG, first exit criterion)

`Start/SpaceNProg.lean`: tape programs with a nondeterministic choice, their big-step semantics,
and compilation into well-formed nondeterministic offline machines with compiler correctness.
-/

#check @Complexity.Space.NProg.path_of_exec
#check @Complexity.Space.NProg.machine_wellFormed
#check @Complexity.Space.NProg.accepts_of_exec

/-! ## Generalized star height one for `coreLang` and `A₄` (M28-STARHEIGHT-ONE-A4)

`Start/StarHeightLocalDFA.lean`: finite-state checks and strictly locally testable languages.
`Start/StarHeightCoreCode.lean`: the first-return code `coreX` to state `0` (a star-free prefix
code) and the factorization of every word.  `Start/StarHeightCoreIdentity.lean`: the identity
`3·coreCount u + acCount u = |u|₀ + Σᵢ dᵢ·Nᵢ(u)` for words in state `0`.
`Start/StarHeightCoreClassCheck.lean`, `Start/StarHeightCoreClasses.lean`: the twelve classes are
star-free and their stars are strictly locally testable; the counting languages have height one.
`Start/StarHeightCoreHeight.lean`: `coreLang k n` has height at most one for every `n`, and every
language recognized by `A₄` has height at most one.
-/

#check @GeneralizedStarHeight.coreX_prefixCode
#check @GeneralizedStarHeight.coreX_height
#check @GeneralizedStarHeight.core_identity
#check @GeneralizedStarHeight.Fcls_kstar_eq
#check @GeneralizedStarHeight.acCount_height
#check @GeneralizedStarHeight.coreLang_height_one_all
#check @GeneralizedStarHeight.coreLang_height_one
#check @GeneralizedStarHeight.height_one_alternatingGroup_four

/-! ## Abelian normal subgroups of index three (M28-STARHEIGHT-INDEX-THREE)

`Start/StarHeightIndexThreeAll.lean`: every language recognized by a finite group with an abelian
normal subgroup of index `3` has generalized star height at most one.
-/

#check @GeneralizedStarHeight.zcount_height_one_mod
#check @GeneralizedStarHeight.height_one_of_abelian_index_three

/-! ## The kind skeleton for λPω̲ (M29-EP-CUBE-REST, partial)

`Start/PTSExpansionLambdaPOmegaBarSkel.lean`: the kind skeleton (object binders kept) is invariant
under substitution of objects and constructors; it is the measure of constructor-level hereditary
substitution.  Expansion postponement for λPω̲ is not proved.
-/

#check @PureTypeSystem.Expr.skelK_subst
#check @PureTypeSystem.Expr.skelK_size_pi_kind

/-! ## Nondeterministic tape programs: completeness of acceptance (M22-NONDET-PROG, partial)

`Start/SpaceNProgConverse.lean`: every accepting run of the machine compiled from a
nondeterministic program comes from an execution of the program, and the resulting `NSPACE`
membership given a space bound on the compiled machine.
-/

#check @Complexity.Space.NProg.exec_of_accepts
#check @Complexity.Space.NProg.nspace_of_exec

/-! ## Nondeterministic tape programs: `NSPACE` from the loop form (M22-NONDET-PROG)

`Start/SpaceNProgLoop.lean`: relocation of the compiled table, the invariant of reachable
configurations of a compiled loop, and membership in `NSPACE` from the loop form.
-/

#check @Complexity.Space.NProg.nspace_loop

/-! ## Bourne's Conjectures 4.11 and 4.12 in full (M28-STARHEIGHT-BOURNE-411)

`Start/StarHeightBourne.lean`: every letter-in-state count of a translation automaton on a finite
`ZMod 3`-vector space has height at most one modulo every `n` (character sums over the dual
reduce to one dimension), and every language recognized by a finite group with an abelian normal
subgroup `N` such that `G ⧸ N` is abelian of exponent `3` has height at most one.
-/

#check @GeneralizedStarHeight.charSum_zcount
#check @GeneralizedStarHeight.vcount_height_one
#check @GeneralizedStarHeight.height_one_of_abelian_normal_exponent_three

/-! ## Groups of order less than `20` (M28-STARHEIGHT-ORDER-LT-20)

`Start/GroupOrderLtTwenty.lean`: every finite group of order less than `20` has an abelian normal
subgroup of index at most `3`.  `Start/StarHeightOrderLtTwenty.lean`: every language recognized
by such a group has height at most one.
-/

#check @GeneralizedStarHeight.exists_abelian_normal_index_le_three
#check @GeneralizedStarHeight.height_one_of_card_lt_twenty

/-! ## Abelian-by-`Z₄` and the Frobenius group `F₂₀` (M28-STARHEIGHT-INDEX-FOUR, conditional)

`Start/StarHeightIndexFour.lean`: under `Z4CoreHeightOne` (letter-in-state-`0` counts of translation
automata on `ZMod 4` have height at most one modulo every `n`), every language recognized by a
finite group with an abelian normal subgroup of index `4` and cyclic quotient has height at most
one; `F20` (the affine maps `x ↦ a·x + b` of `ZMod 5`) is such a group.
`Start/StarHeightZ4Core.lean`: the core when the displacements take at most one nonzero value
(`0/1`, `0/3`, `0/2`), and `Z4CoreHeightOne` from the two open cases `Z4CoreRot2` (a letter of
displacement `2` with a letter of odd displacement) and `Z4CorePM1` (displacements `1` and `3`).
`Start/StarHeightAperiodic.lean`: Schützenberger's theorem, direction aperiodic ⇒ star-free
(local-divisor proof), and a decidable DFA certificate corollary.
`Start/StarHeightZ4PM1.lean` (with `Start/StarHeightZ4Walk.lean`, `Start/StarHeightZ4Classes.lean`,
`Start/StarHeightZ4Moving.lean`): `Z4CorePM1` is proved, so `Z4CoreHeightOne` and the `F20` result
depend only on `Z4CoreRot2`.
-/

#check @GeneralizedStarHeight.height_one_of_abelian_cyclic_index_four
#check @GeneralizedStarHeight.height_one_F20_of_core
#check @GeneralizedStarHeight.z4core_rot01
#check @GeneralizedStarHeight.z4core_rot03
#check @GeneralizedStarHeight.z4core_rot02
#check @GeneralizedStarHeight.z4core_of_rot2_pm1
#check @GeneralizedStarHeight.height_one_F20_of_rot2_pm1
#check @GeneralizedStarHeight.Aperiodic.starFree_of_aperiodic
#check @GeneralizedStarHeight.Aperiodic.starFree_of_dfa
#check @GeneralizedStarHeight.z4core_pm1
#check @GeneralizedStarHeight.z4core_of_rot2
#check @GeneralizedStarHeight.height_one_F20_of_rot2

/-! ## Star-free implies aperiodic; the `ROT2` obstruction (M28-STARHEIGHT-ROT2-OBSTRUCTION)

`Start/StarHeightStarFreeAperiodic.lean`: the converse of Schützenberger's theorem, in
combinatorial form (`u vᴺ w ∈ L ↔ u vᴺ⁺¹ w ∈ L` for star-free `L`).
`Start/StarHeightRot2Obstruction.lean`: for the displacements `(0, 1, 2)` on `ZMod 4`, the
first-return code to `0` is not star-free, and a star-free language on which `#b + 2#c` is
constant modulo `4` contains no long run of `c`.
-/

#check @GeneralizedStarHeight.aperiodic_of_starFree
#check @GeneralizedStarHeight.rot2_Xc_not_starFree
#check @GeneralizedStarHeight.rot2_no_long_c_run

/-! ## Index four under a condition on the letters (M28-STARHEIGHT-INDEX-FOUR-LETTERS)

`Start/StarHeightIndexFourLetters.lean`: abelian-by-`Z₄` with cyclic quotient, unconditionally,
when no letter maps to the element of order `2` of the quotient, or no letter maps to an element
of order `4`; for `F20`, when no letter is `x ↦ -x + β`, or no letter is `x ↦ ±2x + β`.
-/

#check @GeneralizedStarHeight.height_one_of_abelian_cyclic_index_four_of_letters
#check @GeneralizedStarHeight.height_one_F20_of_letters

/-! ## The `Z_p` core and abelian normal subgroups of prime index (M28-STARHEIGHT-Z5-CORE,
M28-STARHEIGHT-INDEX-FIVE)

`Start/StarHeightZpWalk.lean`, `Start/StarHeightZpPairs.lean`, `Start/StarHeightZpCore.lean`,
`Start/StarHeightZpCoreHeight.lean`: letter-in-state-`0` counts of translation automata on
`ZMod p` have height at most one modulo every `n`, for every prime `p` (`zpcore`; `p = 5`:
`z5core`, Bourne's Question 5.8 for `r = 5`).
`Start/StarHeightIndexPrime.lean`: every finite group with an abelian normal subgroup of prime
index; index `5`; the nonabelian group `Z₁₁ ⋊ Z₅` of order `55`.
-/

#check @GeneralizedStarHeight.zpcore
#check @GeneralizedStarHeight.z5core
#check @GeneralizedStarHeight.height_one_of_abelian_prime_index
#check @GeneralizedStarHeight.height_one_of_abelian_index_five
#check @GeneralizedStarHeight.height_one_G55

/-! ## Elementary abelian quotients, the `H`-core, and the PST candidate
(M28-STARHEIGHT-ELEMENTARY-QUOTIENT, M28-STARHEIGHT-HCORE-REDUCTION, M28-STARHEIGHT-PST-CANDIDATE,
M28-STARHEIGHT-S3-CORE, M28-STARHEIGHT-ORDER-LT-24)

`Start/StarHeightElementary.lean`: abelian normal subgroups with elementary abelian quotient, for
every prime; `p = 2` and `p = 3` as corollaries; `(Z₁₁ × Z₁₁) ⋊ (Z₅ × Z₅)`.
`Start/StarHeightHCore.lean`: the `H`-core and the reduction of every abelian-by-`H` group to it.
`Start/StarHeightS4.lean`: `S₄` over the `S₃`-core.
`Start/StarHeightPSTLanguage.lean`, `Start/StarHeightPST.lean`: the PST candidate `L_PST`, its
automaton, its recognizer `S₄ × Z₂`, and its reductions to `S₄` and to one `S₃` coset count.
`Start/StarHeightPSTObstruction.lean`, `Start/StarHeightPSTReturns.lean`: `L_PST` is recognized by
no metabelian group, and in no permutation recognizer is its first-return code star-free.
`Start/GroupOrderLtTwentyFour.lean`, `Start/StarHeightOrderLtTwentyFour.lean`: groups of order
`< 24`, with a centralizer hypothesis in order `20` that excludes `F₂₀`.
`Start/StarHeightDFAReturns.lean`: star-free first returns give height one, for any automaton.
`Start/StarHeightPSTHeightOne.lean`: `L_PST` has generalized star height exactly one (three
automata with height-one state languages; the `S₄` one has star-free first returns).
`Start/StarHeightPSTRecognizer.lean`: every language recognized by the PST morphism `S₄ × Z₂` has
height at most one.
`Start/GroupOrderTwentyF20.lean`, `Start/StarHeightOrderLtTwentyFourF20.lean`: a group of order `20`
with a self-centralizing Sylow `5`-subgroup is `F₂₀`; hence every group of order `< 24` other than
`F₂₀`, and under `Z4CoreRot2` every group of order `< 24`.
`Start/StarHeightCosetFamily.lean`: a separating family of height-one observers (in particular the
cosets of subgroups meeting in `{1}`) gives height one; the bridge from a permutation automaton.
`Start/StarHeightRenaming.lean`: reading the letters through any map of a finite alphabet preserves
generalized star height.
`Start/StarHeightS4Classes.lean`, `Start/StarHeightS4TwoLetters.lean`: the five generating pairs of
`S₄` up to conjugation and a swap; every language over two letters recognized by `S₄` has height at
most one.
`Start/StarHeightLift.lean`: observers of words that determine the value give height one; the lift
theorem (good coset automata of a finite group `E` over `G` whose good subgroups meet in `ker π`).
`Start/StarHeightS4Coxeter.lean`: every language recognized by `S₄` over the Coxeter transpositions
`(0 1)`, `(1 2)`, `(2 3)` has height at most one (two auxiliary 4-state automata, the pairing
automaton and the length parity determine the element).
`Start/StarHeightS4ThreeBase.lean`, `Start/StarHeightS4ThreeHitsA.lean`,
`Start/StarHeightS4ThreeHitsB.lean`: the same for ten further classes of generating triples of `S₄`
whose good coset automata do not separate `S₄`, through signed lifts of order `192`.
`Start/StarHeightS4ThreeTable.lean`, `Start/StarHeightS4ThreeCertsA.lean`–`E`,
`Start/StarHeightS4ThreeLetters.lean` (M28-STARHEIGHT-S4-THREE): every language over three letters
recognized by `S₄`, none of whose letters is a double transposition, has height at most one (a
three-stage reduction to `56` class representatives up to conjugation and renaming of letters).
`Start/StarHeightS4DoubleTransposition.lean` (M28-STARHEIGHT-S4-DOUBLE-TRANSPOSITION, partial): if
a letter is a double transposition and `T` is onto `S₄`, no single good automaton (letters cycles
through the base) separates `V₄`; the statement for finite families (`FamilyObstruction`) is open.
-/

#check @GeneralizedStarHeight.vcount_height_one_prime
#check @GeneralizedStarHeight.height_one_of_abelian_normal_exponent_prime
#check @GeneralizedStarHeight.height_one_of_abelian_normal_exponent_two
#check @GeneralizedStarHeight.height_one_of_abelian_normal_exponent_three_of_prime
#check @GeneralizedStarHeight.height_one_G3025
#check @GeneralizedStarHeight.HCoreHeightOne
#check @GeneralizedStarHeight.hcore_zmod_four_iff
#check @GeneralizedStarHeight.hcore_zmod_prime
#check @GeneralizedStarHeight.height_one_of_abelian_normal_of_core
#check @GeneralizedStarHeight.height_one_of_abelian_normal_of_core_equiv
#check @GeneralizedStarHeight.height_one_S4_of_core
#check @GeneralizedStarHeight.PST.LPST_eq
#check @GeneralizedStarHeight.PST.LPST_recognized
#check @GeneralizedStarHeight.PST.pst_candidate_height_one_of_S4
#check @GeneralizedStarHeight.PST.pst_candidate_height_one_of_core
#check @GeneralizedStarHeight.PST.pst_candidate_iff
#check @GeneralizedStarHeight.PST.pst_not_metabelian
#check @GeneralizedStarHeight.PST.pst_not_abelian_by_abelian
#check @GeneralizedStarHeight.PST.pst_firstReturn_not_starFree
#check @GeneralizedStarHeight.height_one_of_card_lt_twentyfour_of_centralizer
#check @GeneralizedStarHeight.height_one_of_starFree_returns
#check @GeneralizedStarHeight.DFAReturn.runQ_eq_kstar_mul
#check @GeneralizedStarHeight.PST.b0count_mod_two
#check @GeneralizedStarHeight.PST.s4state_height
#check @GeneralizedStarHeight.PST.K_height_one
#check @GeneralizedStarHeight.PST.LPST_height_one
#check @GeneralizedStarHeight.PST.LPST_not_starFree
#check @GeneralizedStarHeight.PST.recog_languages_height_one
#check @GeneralizedStarHeight.PST.pstS4_languages_height_one
#check @GeneralizedStarHeight.mulEquiv_F20_of_centralizer
#check @GeneralizedStarHeight.height_one_of_card_lt_twentyfour
#check @GeneralizedStarHeight.height_one_of_card_lt_twentyfour_of_rot2
#check @GeneralizedStarHeight.height_one_of_separating_family
#check @GeneralizedStarHeight.height_one_of_three_observers
#check @GeneralizedStarHeight.height_one_of_coset_family
#check @GeneralizedStarHeight.obs_runQ
#check @GeneralizedStarHeight.stab_coset_eq_runQ
#check @GeneralizedStarHeight.HasHeightAtMost.map_equiv
#check @GeneralizedStarHeight.HasHeightAtMost.comap
#check @GeneralizedStarHeight.S4Two.classify_pairs
#check @GeneralizedStarHeight.S4Two.height_one_of_mem_proper
#check @GeneralizedStarHeight.S4Two.height_one_S4_two_letters
#check @GeneralizedStarHeight.S4Two.height_one_S4_two_values
#check @GeneralizedStarHeight.S4Two.height_one_S4_card_two
#check @GeneralizedStarHeight.height_one_of_determined
#check @GeneralizedStarHeight.height_one_of_lift
#check @GeneralizedStarHeight.S4Cox.coxT_eq_dec
#check @GeneralizedStarHeight.S4Cox.height_one_S4_coxeter
#check @GeneralizedStarHeight.S4Three.good_baseN
#check @GeneralizedStarHeight.S4Three.C0132_0213_1230.height_one
#check @GeneralizedStarHeight.S4Three.C0132_0213_1320.height_one
#check @GeneralizedStarHeight.S4Three.C0132_0213_2103.height_one
#check @GeneralizedStarHeight.S4Three.C0132_0231_1023.height_one
#check @GeneralizedStarHeight.S4Three.C0132_1023_1230.height_one
#check @GeneralizedStarHeight.S4Three.C0132_1203_1320.height_one
#check @GeneralizedStarHeight.S4Three.C0132_1203_2310.height_one
#check @GeneralizedStarHeight.S4Three.C0132_1203_3021.height_one
#check @GeneralizedStarHeight.S4Three.C0231_1203_2310.height_one
#check @GeneralizedStarHeight.S4Three.C0231_1302_2310.height_one
#check @GeneralizedStarHeight.S4Three.height_one_of_tableOK
#check @GeneralizedStarHeight.S4Three.classHeight
#check @GeneralizedStarHeight.S4Three.height_one_S4_three_letters
#check @GeneralizedStarHeight.S4Three.height_one_S4_three_letters_or_proper
#check @GeneralizedStarHeight.S4Dbl.cycleLetters_of_good
#check @GeneralizedStarHeight.S4Dbl.trichotomy
#check @GeneralizedStarHeight.S4Dbl.mem_of_trichotomy
#check @GeneralizedStarHeight.S4Dbl.dbl_obstruction
#check @GeneralizedStarHeight.S4Dbl.not_determined_single
#check @GeneralizedStarHeight.S4Dbl.not_determined_small
#check @GeneralizedStarHeight.S4Dbl.FamilyObstruction

/-! ## Scattered subword counts: length at most three, and the unitriangular group `UT(4, Z/n)`

`Start/StarHeightNilpotent.lean` (M28-STARHEIGHT-NILPOTENT-THREE): `scount w u` counts the
occurrences of `w` as a scattered subword of `u`.  For distinct letters `a, b, c` and the letter
map `ψ` sending `c` to `a`, `scount [a,b,c] u + scount [a,a,b] (ψ u) = |u|_c · scount [a,b] u +
scount [a,a,b] u + scount [c,c,b] u`; with PST Theorem 7.4 for every modulus this gives height at
most one for `{u | scount w u ≡ k (mod n)}` whenever `|w| ≤ 3`, for every `n`.
`Start/StarHeightUT4.lean`: every language recognized by `UT(4, Z/n)` has height at most one.
`Start/StarHeightNilpotentFour.lean` (M28-STARHEIGHT-NILPOTENT-FOUR, partial): the shapes
`xⁱ y zʲ` (`i, j < p`) modulo a prime `p`, and every word of length four over two letters modulo an
odd prime.  Open: `L(abac, k, p)` and the other length-four words with a nonzero coefficient in a
Lie bracket `[[x,y],[z,t]]`.
-/

#check @GeneralizedStarHeight.scount
#check @GeneralizedStarHeight.scount_abc_identity
#check @GeneralizedStarHeight.height_one_scount_pst
#check @GeneralizedStarHeight.height_one_scount_le_three
#check @GeneralizedStarHeight.height_one_abc_mod_four
#check @GeneralizedStarHeight.UT4
#check @GeneralizedStarHeight.height_one_UT4
#check @GeneralizedStarHeight.height_one_scount_xyz_mod_prime
#check @GeneralizedStarHeight.height_one_aabb_mod_prime
#check @GeneralizedStarHeight.height_one_two_letters_length_four_mod_prime

/-! ## Two letters modulo 2, saturation, the Frattini corollary, and the shear reduction

`Start/StarHeightNilpotentFourTwo.lean` (M28-STARHEIGHT-NILPOTENT-FOUR-TWO-LETTERS): a count that is
`m` times a good count is good; every two-letter word of length four except `xxyy` and `yyxx`
modulo 2; `xxyy` and `yyxx` are good modulo `n` together; if the subgroup generated by the
commutators and the `p`-th powers of a finite group is abelian, every language it recognizes has
height at most one.
`Start/StarHeightShear.lean` (M28-STARHEIGHT-SHEAR, partial): `L(abac, k, p)` and `L(abca, k, p)`
reduce to the letter-in-state counts `shcount p q` of the shear automaton on `(Z/p)²`, for every
prime `p`; at `p = 2` the reduction is an equivalence.  Open: `shear_height_one`.
-/

#check @GeneralizedStarHeight.GoodCount.of_mul_eq
#check @GeneralizedStarHeight.height_one_two_letters_length_four_mod_two
#check @GeneralizedStarHeight.goodMod_xxyy_iff
#check @GeneralizedStarHeight.height_one_of_frattini_abelian
#check @GeneralizedStarHeight.height_one_abac_of_shear
#check @GeneralizedStarHeight.height_one_abca_of_shear
#check @GeneralizedStarHeight.shear_mod_two_iff_abac

/-! ## The `Z₄` core modulo 2, and coloured pair counts

`Start/StarHeightZ4ModTwo.lean` (M28-STARHEIGHT-Z4-MOD-TWO): the identity
`vcount δ q x ≡ vcount δ₂ q̄ x + vcount δ₁ (q + 2) x + vcount δ₃ (q̄, 1) x (mod 2)` splits a letter-in-state
count on `ZMod 4` into two translation automata on `(Z/2)ʳ` and a walk without rotation `2`; hence
the `Z₄` core modulo 2 (so `Z4Rot2Abc` modulo 2), abelian-by-`Z₄` groups whose kernel has
exponent 2, the wreath product principle at exponent 2, and `Z₂ ≀ Z₄`.
`Start/StarHeightColouredPairs.lean` (M28-STARHEIGHT-SHEAR, R2): `scount abac` and `scount aabb` as
pair sums over prefixes; modulo 2 every coloured pair count of the parity walk is as hard as
`L(abac, k, 2)`.
-/

#check @GeneralizedStarHeight.vcount_z4_mod_two
#check @GeneralizedStarHeight.z4core_mod_two
#check @GeneralizedStarHeight.z4Rot2Abc_mod_two
#check @GeneralizedStarHeight.height_one_of_abelian_cyclic_index_four_two
#check @GeneralizedStarHeight.height_one_of_exponent_two_kernel
#check @GeneralizedStarHeight.height_one_Z2_wr_Z4
#check @GeneralizedStarHeight.scount_abac_eq_wpair
#check @GeneralizedStarHeight.scount_aabb_eq_wpair
#check @GeneralizedStarHeight.scount_abac_cast_cpair
#check @GeneralizedStarHeight.scount_aabb_cast_cpair
#check @GeneralizedStarHeight.goodMod_two_cpair_row
#check @GeneralizedStarHeight.goodMod_two_cpair_col
#check @GeneralizedStarHeight.cpair_mod_two_reduce
#check @GeneralizedStarHeight.cpair_mod_two_iff_abac

/-! ## The core modulo 2, the order-eight cores, and the Lie barrier

`Start/StarHeightCoreModTwo.lean` (M28-STARHEIGHT-CORE-MOD-TWO): `HCoreModTwo H` (every prefix-product
count of `H` has height at most one modulo 2); the `ZMod 4` and `ZMod p` instances; the wreath
product principle at exponent 2 with the quotient's core modulo 2 (no hypothesis on the walk);
`S₄` from the `S₃`-core modulo 2; central extensions by `Z₂` (e.g. of `A₄`).
`Start/StarHeightOrderEightCores.lean`: `L(aabb, k, 2)` is a count on `Z₄ × Z₂` and `L(abac, k, 2)`
a count on `Z₂ ≀ Z₂` (order 8), so both follow from the corresponding core modulo 2.
`Start/StarHeightLieBarrier.lean` (M28-STARHEIGHT-LIE-BARRIER): `L(abac, 1, 2)` is not recognized
by any finite group whose `2`-subgroups are metabelian (e.g. products of copies of `S₄`).
-/

#check @GeneralizedStarHeight.HCoreModTwo
#check @GeneralizedStarHeight.HCoreHeightOne.modTwo
#check @GeneralizedStarHeight.HCoreModTwo.of_mulEquiv
#check @GeneralizedStarHeight.hcoreModTwo_zmod_four
#check @GeneralizedStarHeight.hcoreModTwo_zmod_prime
#check @GeneralizedStarHeight.height_one_of_exponent_two_normal_of_core_mod_two
#check @GeneralizedStarHeight.height_one_of_exponent_two_normal_of_core_mod_two_equiv
#check @GeneralizedStarHeight.height_one_S4_of_core_mod_two
#check @GeneralizedStarHeight.height_one_of_central_order_two_of_core_mod_two
#check @GeneralizedStarHeight.height_one_of_central_order_two_over_A4_of_core_mod_two
#check @GeneralizedStarHeight.scount_aabb_eq_psum
#check @GeneralizedStarHeight.scount_aabb_cast_z4z2
#check @GeneralizedStarHeight.aabb_mod_two_iff_z4z2
#check @GeneralizedStarHeight.aabb_mod_two_of_core
#check @GeneralizedStarHeight.height_one_two_letters_length_four_mod_two_of_core
#check @GeneralizedStarHeight.Z2WrZ2
#check @GeneralizedStarHeight.cpair_abac_cast_wreath
#check @GeneralizedStarHeight.abac_mod_two_iff_wreath
#check @GeneralizedStarHeight.abac_mod_two_of_core
#check @GeneralizedStarHeight.TwoSubgroupsMetabelian
#check @GeneralizedStarHeight.not_recognizes_abac
#check @GeneralizedStarHeight.not_recognizes_abac_pi
#check @GeneralizedStarHeight.not_recognizes_abac_perm_four
#check @GeneralizedStarHeight.TwoSubgroupsMetabelian.pi
#check @GeneralizedStarHeight.TwoSubgroupsMetabelian.prod
#check @GeneralizedStarHeight.TwoSubgroupsMetabelian.of_metabelian
#check @GeneralizedStarHeight.TwoSubgroupsMetabelian.of_card_dvd_eight
#check @GeneralizedStarHeight.twoSubgroupsMetabelian_perm_four

/-! ## `L(aabb, k, 2)` and good groups (M28-STARHEIGHT-NILPOTENT-AABB-TWO, M28-STARHEIGHT-GROUP-HEIGHT-ONE)

`Start/StarHeightAabbTwo.lean`: modulo 2 the two `Z₄ × Z₂` counts of `aabb` are three `Z₄` counts
plus a function of the letter counts modulo 8 (identity (I), `aabb_z4z2_cast_z4`), so
`L(aabb, k, 2)` has height at most one, and every two-letter word of length 4 is done modulo
every prime.
`Start/StarHeightGroupHeightOne.lean`: `GroupHeightOne G` (every language recognized by `G` has
height at most one) is closed under isomorphisms, subgroups, quotients and finite products.
-/

#check @GeneralizedStarHeight.aabb_z4z2_cast_z4
#check @GeneralizedStarHeight.goodMod_aabb_two
#check @GeneralizedStarHeight.goodMod_bbaa_two
#check @GeneralizedStarHeight.height_one_aabb_mod_two
#check @GeneralizedStarHeight.height_one_two_letters_length_four_mod_two_all
#check @GeneralizedStarHeight.height_one_two_letters_length_four_mod_prime_all
#check @GeneralizedStarHeight.GroupHeightOne
#check @GeneralizedStarHeight.GroupHeightOne.univ
#check @GeneralizedStarHeight.GroupHeightOne.of_mulEquiv
#check @GeneralizedStarHeight.GroupHeightOne.of_injective
#check @GeneralizedStarHeight.GroupHeightOne.of_surjective
#check @GeneralizedStarHeight.GroupHeightOne.prod
#check @GeneralizedStarHeight.GroupHeightOne.pi
#check @GeneralizedStarHeight.GroupHeightOne.of_dvd_pi
#check @GeneralizedStarHeight.groupHeightOne_of_comm
#check @GeneralizedStarHeight.groupHeightOne_Z2WrZ4
#check @GeneralizedStarHeight.groupHeightOne_UT4
#check @GeneralizedStarHeight.groupHeightOne_alternatingGroup_four
#check @GeneralizedStarHeight.groupHeightOne_of_abelian_prime_index
#check @GeneralizedStarHeight.groupHeightOne_of_frattini_abelian
#check @GeneralizedStarHeight.groupHeightOne_of_exponent_two_normal_z4

/-! ## λPω̲: canonical judgement and object-level hereditary substitution (M29-EP-CUBE-REST, partial)

`Start/PTSExpansionLambdaPOmegaBarCanon.lean`: the canonical judgement `HasTypeNW` (β-normal
subjects and types; in the application rule the result type is a normal form of the instantiated
codomain; arguments are not restricted to base-erased ones).
`Start/PTSExpansionLambdaPOmegaBarObj.lean`: object-level hereditary substitution for λPω̲, by
induction on the erasure of the substituted variable's type; object substitution never changes the
erasure of a normal type.  Constructor-level hereditary substitution and expansion postponement
for λPω̲ are not proved.
-/

#check @PureTypeSystem.HasTypeNW.toHasTypeR
#check @PureTypeSystem.HasTypeNW.hsubst_obj

/-! ## Expansion postponement for λPω̲ (M29-EP-CUBE-REST)

`Start/PTSExpansionLambdaPOmegaBarCon.lean`: constructor-level hereditary substitution for λPω̲,
by strong induction on the size of the kind skeleton of the substituted variable's kind; a created
redex at an object binder is fired by `hsubst_obj`.
`Start/PTSExpansionLambdaPOmegaBarEP.lean`: every reduction-only λPω̲ derivation normalizes to a
canonical one (`HasTypeR.normalizeNW`), product normalization, and expansion postponement for
λPω̲ (TLCA open problem 23, the λPω̲ corner of the cube).
-/

#check @PureTypeSystem.HasTypeNW.hsubst_con
#check @PureTypeSystem.HasTypeR.normalizeNW
#check @PureTypeSystem.lambdaPOmegaBar_productNormalizationR
#check @PureTypeSystem.lambdaPOmegaBar_expansionPostponement

/-! ## Parigot's λμ (M23-LAMBDA-MU)

`Start/LambdaMu.lean`: typed λμ (terms and name variables in one de Bruijn space), β, structural
and renaming reduction, subject reduction, and call/cc typed by Peirce's law in every context.
`Start/LambdaMuCPS.lean`: a CPS translation into the Curry-style simply typed calculus with types
`A ↦ ¬¬A*` (answer type the base type); it preserves typing, and every λμ step becomes a
β-conversion of the images (β and renaming steps are forward reductions).  Strict simulation and
strong normalization of typed λμ are not proved.
-/

#check @LambdaMu.subject_reduction
#check @LambdaMu.typ_callcc
#check @LambdaMu.typing_cps
#check @LambdaMu.cps_step
#check @LambdaMu.cps_beta
#check @LambdaMu.cps_rename

/-! ## The groupoid model and the independence of UIP (M23-GROUPOID-MODEL, M23-UIP-INDEPENDENT)

`Start/GrpdGrothendieck.lean`: the Grothendieck construction of a functor into `Grpd` is a
groupoid, with its projection and the functor induced by a substitution.
`Start/CwaGroupoid.lean`: Hofmann–Streicher's groupoid model as a category with attributes
(`Ty Γ := Γ ⥤ Grpd`, comprehension by the Grothendieck construction, pullback squares proved).
`Start/GrpdIdTypes.lean`, `Start/CwaGroupoidId.lean`: its identity types (`Id A` at `(γ, a, b)` is
the discrete groupoid on the fibre morphisms `a ⟶ b`; `J` is transport), with all the laws of
`Cwa.IdStruct` holding strictly.  `Start/CwaGroupoidUIP.lean`: UIP fails in the groupoid model
(the one-object groupoid whose automorphism group is `ℤ/2`, `Bool` under `xor`), and holds in the set model,
so neither UIP nor its negation follows from the identity-type rules.  Π-types in the groupoid
model are not constructed.
-/

#check @GrpdModel.grpdCwa
#check @GrpdModel.grpdIdStruct
#check @GrpdModel.grpdIdStruct_not_UIP
#check @GrpdModel.uip_independent

/-! ## Call-by-need (M25-CBNEED-MACHINE, M25-CBNEED-COST)

`Start/LazyMachine.lean`: a lazy abstract machine in the style of Sestoft (heap of thunks, black
holes and values; update markers), deterministic; once a cell holds a value it keeps it, and in
any run each address is forced from a thunk at most once.
`Start/LazyKrivine.lean`: the lazy machine is simulated by the Krivine machine; it halts exactly
when the Krivine machine does, with the same result, never meets a black hole when the Krivine
machine halts, and makes no more β transitions.
`Start/LazyCost.lean`: on the family `tfam n` the lazy machine makes `2n + 1` β transitions and the
Krivine machine `2ⁿ + n`.  A time cost model for call-by-need is not proved.
-/

#check @Lazy.LTrans.deterministic
#check @Lazy.LRun.value_persist
#check @Lazy.LRun.forced_nodup
#check @Lazy.sim_run
#check @Lazy.halts_iff
#check @Lazy.result_agree
#check @Lazy.no_blackhole
#check @Lazy.beta_le
#check @Lazy.beta_le_of_whnIn
#check @Lazy.cbneed_exponential_gap

/-! ## Call-by-push-value (M25-CBPV)

`Start/CBPV.lean`: value and computation types, thunk and force, the typing judgement and the
reduction of CBPV; the call-by-name and the call-by-value translations of a simply typed source
preserve typing; a call-by-name step becomes one CBPV step followed by administrative
`force (thunk M) ⇝ M` contractions, a call-by-value β step becomes four CBPV steps, and every
call-by-value step `t → t'` gives `tv t →⁺ M` and `tv t' →* M`.
-/

#check @CBPV.tn_typing
#check @CBPV.tv_typing
#check @CBPV.tn_sim
#check @CBPV.tv_beta
#check @CBPV.tv_sim

/-! ## Towards strong normalization of λμ (M23-LAMBDA-MU-SN, partial)

`Start/LambdaMuSN.lean`: SN as `Acc` of reverse `Step`, its closure properties, the reducibility
candidates with CR1/CR2 and reducibility of SN variable-headed spines, and the stack form of the
candidates.  `LambdaMu.sn_of_typ` is not proved.
-/

#check @LambdaMu.red_cr
#check @LambdaMu.red_iff_stk
#check @LambdaMu.sn_app_varHead

/-! ## λP2: expansion postponement reduced to hereditary substitution (M29-EP-IMPREDICATIVE)

`Start/PTSExpansionLambdaP2.lean`: in every corner of the cube, hereditary substitution on
canonical derivations (`HSubstNW`) implies normalization of derivations, product normalization
and expansion postponement; for λPω̲ the property holds.  `HSubstNW (cubeSpec lambdaP2)` is not
proved.
-/

#check @PureTypeSystem.HasTypeR.normalizeNW_of_hsubst
#check @PureTypeSystem.productNormalizationR_of_hsubst
#check @PureTypeSystem.expansionPostponement_of_hsubst
#check @PureTypeSystem.lambdaP2_expansionPostponement_of_hsubst
#check @PureTypeSystem.hsubstNW_lambdaPOmegaBar

/-! ## Π in the groupoid model: the Π-groupoid and its functoriality (M23-GROUPOID-PI)

`Start/GrpdSect.lean`: the groupoid `Sect F` of sections of a functor `F : X ⥤ Grpd`, and
transport of sections `trans B K i j θ` along a natural transformation, strictly functorial
(`trans_id`, `trans_comp`, `trans_congr`).  `Start/GrpdPi.lean`: the fibre inclusion `fibI`, the
comparison `piTheta` of two fibres along a morphism of the base, and the dependent product
`PiF A B : Γ ⥤ Grpd`, whose `map_id` and `map_comp` hold strictly.  `Cwa.PiStruct grpdCwa` is not
proved: the missing equation is the Beck–Chevalley law `σ ⋙ PiF A B = PiF (σ ⋙ A) (extend σ A ⋙ B)`.
-/

#check @GrpdModel.Sect
#check @GrpdModel.Sect.groupoid
#check @GrpdModel.trans
#check @GrpdModel.trans_id
#check @GrpdModel.trans_comp
#check @GrpdModel.fibI
#check @GrpdModel.piTheta
#check @GrpdModel.PiF

/-! ## The substitution calculus of λμ (M23-LAMBDA-MU-SN)

`Start/LambdaMuSubstLemmas.lean`: the four composition laws of renaming and substitution for the
λμ-terms of `Start/LambdaMu.lean`, where names and term variables share one index space, the unit
laws, the β-commutation law `subst_single`, and the commutation of structural substitution with an
injective renaming (`sstr_ren`).
-/

#check @LambdaMu.Tm.ren_ren
#check @LambdaMu.Tm.subst_ren
#check @LambdaMu.Tm.ren_subst
#check @LambdaMu.Tm.subst_subst
#check @LambdaMu.Tm.subst_single
#check @LambdaMu.Tm.sstr_ren

/-! ## Type classes by dictionary passing (M25-TYPECLASS-DICT)

`Start/TypeClassDict.lean`: Church-encoded records in System F (`recTy`, `recMk`, `recProj`) and
the dictionary type `dictTy E c τ` of a class at a type, which commutes with type substitution.
`Start/TypeClassElab.lean`: the entailment judgement `Ent`, the source typing judgement `STyping`,
and the elaboration theorems — every entailed constraint has a dictionary (`ent_dict`), every
source derivation elaborates to a System F term of the translated type (`elab_typing`), which is
therefore strongly normalizing (`elab_sn`), and a closed program has the qualified type
`∀ᾱ. C₁τ₁ → ⋯ → Cₙτₙ → ⟦τ⟧` (`elab_program`).  `Start/TypeClassExample.lean`: a concrete
environment with a superclass (`Ord` over `Eq`) and an instance with a context
(`instance Eq b => Eq (a → b)`).
-/

#check @TypeClass.dictTy
#check @TypeClass.dictTy_msubst
#check @TypeClass.typing_recMk
#check @TypeClass.typing_recProj
#check @TypeClass.ent_dict
#check @TypeClass.elab_typing
#check @TypeClass.elab_sn
#check @TypeClass.elab_program
#check @TypeClass.exampleEnv_good
#check @TypeClass.ent_eq_arrow
#check @TypeClass.example_elab

/-! ## Hereditary substitution from strong normalization (M29-EP-IMPREDICATIVE, partial)

`Start/PTSExpansionHSubstSN.lean`: route (iii) — the descent order (reverse β-steps together with
immediate subterms) is well founded below every strongly normalizing expression
(`Expr.acc_descStep_of_sn`), and hereditary substitution on canonical derivations is proved by
induction on it, in every corner of the cube, from the product-premise property `HSubstPi`
(`hsubstNW_of_hsubstPi`, `cube_expansionPostponement_of_hsubstPi`).  `HSubstPi (cubeSpec lambdaP2)`
is not proved.
-/

#check @PureTypeSystem.Expr.acc_descStep_of_sn
#check @PureTypeSystem.hsubstNW_of_hsubstPi
#check @PureTypeSystem.cube_expansionPostponement_of_hsubstPi
#check @PureTypeSystem.hsubstPi_nil_of_hsubstNW

/-! ## A time bound for call-by-need (M25-CBNEED-TIME)

`Start/LazyTime.lean`: a potential argument by transition kind; a run of the lazy machine from
`LState.init t` with `b` β-steps takes at most `5b + 3·(arguments left on the stack) + 1`
transitions, and at most `5b + 1` when it halts with an empty stack.
-/

#check @Lazy.LTrans.potential
#check @Lazy.LRun.time_bound
#check @Lazy.LRun.time_bound_length
#check @Lazy.LRun.time_bound_halt

/-! ## Reduction and substitution in λμ (M23-LAMBDA-MU-SN, partial)

`Start/LambdaMuStep.lean`: commutation of substitution with structural substitution
(`Tm.subst_sstr`), and stability of one-step reduction under injective renaming (`Step.ren`) and
under name-respecting substitution (`Step.subst`).  `LambdaMu.sn_of_typ` is not proved.
-/

#check @LambdaMu.Tm.subst_sstr
#check @LambdaMu.Step.ren
#check @LambdaMu.Step.subst

/-! ## Π in the groupoid model: the Beck–Chevalley law (M23-GROUPOID-PI, partial)

`Start/GrpdPiSub.lean`: the fibre inclusion commutes with context extension (`fibI_extend`), and
the dependent product is stable under substitution (`PiF_sub`).
-/

#check @GrpdModel.fibI_extend
#check @GrpdModel.trans_reindex
#check @GrpdModel.PiF_sub

/-! ## Coherence of the dictionary elaboration (M25-TYPECLASS-COHERENCE, partial)

`Start/TypeClassCoherence.lean`: the β-law of records (`recProj_recMk`), entailment elaboration as
a relation (`DEnt`), uniqueness of dictionaries in the fragment without superclasses and
overlapping instances (`DEnt.unique`, `DEnt.conv`), and coherence of the elaboration of annotated
source terms (`AElab.coherent`, `AElab.conv`).
-/

#check @TypeClass.recProj_recMk
#check @TypeClass.DEnt.typing
#check @TypeClass.DEnt.unique
#check @TypeClass.DEnt.conv
#check @TypeClass.AElab.typing
#check @TypeClass.AElab.coherent
#check @TypeClass.AElab.conv

/-! ## System F with type-equality coercions (M25-SYSTEM-FC)

`Start/SystemFCoerce.lean`: coercions (refl, sym, trans, arrow application, `∀`-congruence,
instantiation, axioms, decomposition), the cast, subject reduction for closed axioms, and progress
for closed terms under the consistency hypothesis.
-/

#check @FCoerce.Typing.preservation
#check @FCoerce.Typing.progress
#check @FCoerce.Typing.safety

/-! ## Measures for the product premise of route (iii) (M29-EP-IMPREDICATIVE, partial)

`Start/PTSExpansionMeasures.lean`: hereditary substitution into sort-typed premises (`HSubstSort`,
stage 1 of the level-stratified measure) is equivalent to `HSubstPi` in every corner of the cube
(`hsubstPi_iff_hsubstSort`); the order "reduct, subterm or type of" has a 2-cycle in λP2 when
types are taken up to conversion (`lambdaP2_upDown_not_acc`).  `HSubstPi (cubeSpec lambdaP2)` is
not proved.
-/

#check @PureTypeSystem.hsubstPi_iff_hsubstSort
#check @PureTypeSystem.cube_expansionPostponement_of_hsubstSort
#check @PureTypeSystem.HasTypeNW.not_lam_of_sort
#check @PureTypeSystem.lambdaP2_upDown_not_acc

/-! ## Structural substitution in λμ (M23-LAMBDA-MU-SN, partial)

`Start/LambdaMuSstr.lean`: two structural substitutions at different names commute
(`Tm.sstr_sstr`), and one-step reduction is stable under structural substitution at a name that is
not a term variable (`Step.sstr`, `Step.sstr_of_typ`).  `LambdaMu.sn_of_typ` is not proved.
-/

#check @LambdaMu.Tm.sstr_sstr
#check @LambdaMu.Tm.sstr_subst
#check @LambdaMu.Step.sstr
#check @LambdaMu.Step.sstr_of_typ

/-! ## Π in the groupoid model: abstraction (M23-GROUPOID-PI, partial)

`Start/GrpdPiLam.lean`: terms of the groupoid model are sections (`tmEquivSect`), currying of
sections (`curry`) and the abstraction `grpdLam`.  Application and `grpdPiStruct` are not built.
-/

#check @GrpdModel.tmEquivSect
#check @GrpdModel.curryMap
#check @GrpdModel.curry
#check @GrpdModel.grpdLam

/-! ## System FC with data types (M25-SYSTEM-FC-TYCON)

`Start/SystemFCTyConTypes.lean`, `Start/SystemFCTyCon.lean`: type constructors and type-level
application, application coercions and their decompositions, data constructors and `case` with
the push rule, axiom schemes; subject reduction, and progress for closed terms when no coercion
relates types with distinct heads.
-/

#check @FCTyCon.CoTyping.substTy
#check @FCTyCon.Typing.preservation
#check @FCTyCon.Consistent.tapps_ne
#check @FCTyCon.consistent_nil
#check @FCTyCon.Typing.progress
#check @FCTyCon.Typing.safety

/-! ## Coherence for unannotated judgements and superclasses (M25-TYPECLASS-COHERENCE)

`Start/TypeClassUnannotated.lean`: erasure of annotations and the correspondence with source
typing, the unambiguity condition `Bidi`, coherence for unambiguous unannotated judgements, and an
ambiguous judgement with two non-convertible elaborations.  `Start/TypeClassSuper.lean`: stability
of dictionary elaboration under instantiation and the superclass case.
-/

#check @TypeClass.AElab.styping
#check @TypeClass.STyping.annotate
#check @TypeClass.Bidi.annot_unique
#check @TypeClass.coherence_unannotated
#check @TypeClass.coherence_unannotated_conv
#check @TypeClass.ambiguous_not_coherent
#check @TypeClass.DEnt.subst
#check @TypeClass.super_coherent

/-! ## Ghelli's divergence for full F<: (M25-FSUB-UNDECIDABLE, partial)

`Start/FsubGhelli.lean`: the goal-reduction step of the subtyping algorithm for full F<:, and an
infinite chain of reductions from Ghelli's goal; two-counter machines for the planned reduction.
-/

#check @FsubGhelli.cycle_step
#check @FsubGhelli.ghelli_chain
#check @FsubGhelli.ghelli_not_acc

/-! ## Strong normalisation of typed λμ (M23-LAMBDA-MU-SN)

`Start/LambdaMuExpand.lean`: the μ- and β-expansion lemmas with stacks, SN under renaming and
under μ-abstraction.  `Start/LambdaMuFund.lean`: the simultaneous substitution of terms for term
variables and stacks for names, the Kripke reducibility candidates, the fundamental lemma, and
strong normalisation of every typed λμ-term, with normalisation of the classical proofs built
with `call/cc`.
-/

#check @LambdaMu.sn_apps_mu
#check @LambdaMu.sn_apps_beta
#check @LambdaMu.sn_mu
#check @LambdaMu.fundamental
#check @LambdaMu.sn_of_typ
#check @LambdaMu.callcc_proof_normalizes

/-! ## Π-types in the groupoid model (M23-GROUPOID-PI)

`Start/GrpdPiApp.lean`: application `uncurryF : Sect (Π A B) → (∫ A ⥤ ∫ B)`, from the unique
factorisation of morphisms of `∫ A` into a fibre morphism and a fibre comparison; β and η; and the
Π-structure of the groupoid model.
-/

#check @GrpdModel.fibI_fibTil
#check @GrpdModel.uncurryF
#check @GrpdModel.grpd_app_lam
#check @GrpdModel.grpd_lam_app
#check @GrpdModel.grpdPiStruct

/-! ## Poll's Lemma 10 repaired (M29-EP-IMPREDICATIVE, M29-EP-CUBE-REST, route C2)

`Start/PTSExpansionPollRepair.lean`: the missing step of Poll's Lemma 10 (canonicalisation of a
sort-typed product judgement) is equivalent, in every corner of the cube, to hereditary
substitution into product premises.
-/

#check @PureTypeSystem.PollProductCanon
#check @PureTypeSystem.hsubstPi_of_pollProductCanon
#check @PureTypeSystem.pollProductCanon_iff_hsubstPi
#check @PureTypeSystem.cube_expansionPostponement_of_pollProductCanon

/-! ## F<:^D and its embedding in full F<: (M25-FSUB-UNDECIDABLE, steps D1–D2)

`Start/FsubRowing.lean`: the linear rules of the algorithm for full F<: (negation swaps the sides,
a `Top`-bounded quantifier needs no bound check, promotion is forced), the deterministic fragment
F<:^D, its embedding in full F<:, determinism of its runs, and the reduction of the first lemma of
the undecidability proof to a machine simulation.
-/

#check @FsubRowing.sub_neg_iff
#check @FsubRowing.SubD.toSub
#check @FsubRowing.subD_iff_run
#check @FsubRowing.DStep.deterministic
#check @FsubRowing.rowingFirstLemma_of_simulation

/-! ## Coherence with superclasses (M25-TYPECLASS-COHERENCE-SUPER)

`Start/TypeClassSuperCoh.lean`: the counterexample showing that a condition on the superclass
closures of the hypotheses is needed, the fragment with superclasses, uniqueness of dictionaries
in it (`DEnt.conv_super`), and coherence for unambiguous judgements.
-/

#check @TypeClass.superClosure_not_coherent
#check @TypeClass.superFragment_supEnv
#check @TypeClass.DEnt.unique_super
#check @TypeClass.DEnt.conv_super
#check @TypeClass.coherence_unannotated_super
#check @TypeClass.coherence_unannotated_super_conv

/-! ## Normalization by evaluation for the simply typed λ-calculus (M23-NBE-STLC)

`Start/StlcNbE.lean`: the Kripke model on renamings, evaluation, reflection and reification, the
normalization function and its soundness by a Kripke logical relation.
`Start/StlcNbEComplete.lean`: the Kripke PER with uniformity, completeness, and decidability of
typed βη-conversion.
-/

#check @StlcNbE.nf
#check @StlcNbE.nf_sound
#check @StlcNbE.nf_complete
#check @StlcNbE.conv_iff_nf_eq
#check @StlcNbE.decidableConv

/-! ## Pierce's simulation of two-counter machines in F<:^D (M25-FSUB-UNDECIDABLE, steps D1–D3)

`Start/FsubPierce.lean`: the encoding of a two-counter machine and its configurations as F<:^D
goals (continuation frames, a trampoline, numerals as nested negated quantifiers), the step lemma,
both directions of halting ↔ deterministic run, conservativity of full F<: over the encoded goals,
the first lemma of Pierce's proof, and the reduction of two-counter halting to subtyping.
-/

#check @FsubPierce.sim_step
#check @FsubPierce.halts_iff_drun
#check @FsubPierce.enc_conservative
#check @FsubPierce.simulation
#check @FsubPierce.rowingFirstLemma
#check @FsubPierce.cm_halts_iff_sub
#check @FsubPierce.cm_halts_iff_subD

/-! ## Minsky's reduction of `k` counters to two (M25-COUNTER-MACHINE-UNDECIDABLE, step B1)

`Start/Minsky.lean`: `k`-counter machines, their compilation into two-counter machines by Gödel
numbering with multiply/divide loops, the step-correctness lemma, and preservation of halting.
-/

#check @Minsky.sim_step
#check @Minsky.halts_iff
#check @Minsky.halts_iff_sub

/-! ## The natural Π-structure of the groupoid model (M23-GROUPOID-PI-NATURAL)

`Start/GrpdPiNatural.lean`: abstraction commutes with substitution, hence the Π-structure of the
groupoid model is natural.
-/

#check @GrpdModel.grpdLam_sub
#check @GrpdModel.grpdNaturalPiStruct

/-! ## Type-directed βη-equivalence for LF (M23-LF-EQUIV, partial)

`Start/LambdaPiLFEquiv.lean`: weak head reduction, the algorithmic equivalence indexed by simple
skeletons, its soundness for βη-conversion, the Kripke logical relation with escape, reflection,
monotonicity and weak head expansion, and the declarative typed equality judgement.
-/

#check @LambdaPi.Eqv
#check @LambdaPi.Eqv.sound
#check @LambdaPi.Eqv.rename
#check @LambdaPi.LR
#check @LambdaPi.LR.escape
#check @LambdaPi.LR.reflect
#check @LambdaPi.LR.rename
#check @LambdaPi.LR.whExpand_left
#check @LambdaPi.TEq
#check @LambdaPi.TEq.betaEtaConv

/-! ## Route (ii) for expansion postponement (M29-EP-IMPREDICATIVE, M29-EP-CUBE-REST)

`Start/PTSExpansionRouteII.lean`: the Tait/Girard predicate on derivations with typed Kripke
candidates, its substitution lemma at `(□,∗)`, the type- and object-application cases, the
abstraction and product cases at the base predicate, and the equivalence of the sort-typed
fundamental lemma with `HSubstSort`.
-/

#check @PureTypeSystem.RouteII.Good
#check @PureTypeSystem.RouteII.Good.isCand
#check @PureTypeSystem.RouteII.Good_subst
#check @PureTypeSystem.RouteII.Good_inst
#check @PureTypeSystem.RouteII.Good.tyApp
#check @PureTypeSystem.RouteII.Good.app
#check @PureTypeSystem.RouteII.NormNW.abstraction
#check @PureTypeSystem.RouteII.NormNW.product
#check @PureTypeSystem.RouteII.hsubstSort_iff_sortFundamental
#check @PureTypeSystem.RouteII.cube_expansionPostponement_of_sortFundamental

/-! ## Size-change termination (M23-SIZE-CHANGE)

`Start/SizeChange.lean`: size-change graphs and their composition, the call-sequence semantics,
the infinite Ramsey theorem for pairs, the closure criterion (both directions), and decidability.
-/

#check @SizeChange.ramsey_pairs
#check @SizeChange.sct_of_criterion
#check @SizeChange.criterion_of_sct
#check @SizeChange.sct_iff_criterion
#check @SizeChange.mem_closureFS_iff
#check @SizeChange.SCT.decidable

/-! ## Erasure of λP2 to λ2 and route (ii) by the erasure (M29-EP-IMPREDICATIVE, round 8)

`Start/PTSErasureP2.lean`: the erasure of λP2 constructors to λ2 skeletons, its commutation with
renaming and substitution (object and constructor substitution), its invariance under
β-conversion of well-typed λP2 terms, and the typed coc redex where it fails.
`Start/PTSRouteIIErased.lean`: the route (ii) predicate indexed by the erased skeleton, with the
object- and type-application cases in erased form.
-/

#check @PureTypeSystem.ErasureP2.er
#check @PureTypeSystem.ErasureP2.er_junk
#check @PureTypeSystem.ErasureP2.er_subst
#check @PureTypeSystem.ErasureP2.er_instantiate_obj
#check @PureTypeSystem.ErasureP2.er_instantiate
#check @PureTypeSystem.ErasureP2.er_beta
#check @PureTypeSystem.ErasureP2.er_conv
#check @PureTypeSystem.ErasureP2.er_beta_fails_coc
#check @PureTypeSystem.RouteII.GoodE
#check @PureTypeSystem.RouteII.GoodE.reduceType
#check @PureTypeSystem.RouteII.GoodE.app
#check @PureTypeSystem.RouteII.GoodE.tyApp
#check @PureTypeSystem.RouteII.NormNW.expand

/-! ## Register-machine macros (M25-KCM-UNIVERSAL, round 8)

`Start/MinskyMacros.lean`: clearing, transfer, copy and multiplication macros for `k`-counter
machines, each with its correctness lemma in place.
-/

#check @Minsky.Macro.clear_run
#check @Minsky.Macro.transfer_run
#check @Minsky.Macro.transfer2_run
#check @Minsky.Macro.copy_run
#check @Minsky.Macro.mul_run

/-! ## The LF equivalence algorithm is a PER (M23-LF-EQUIV-COMPLETE, round 8)

`Start/LambdaPiLFEquivPER.lean`: determinacy of weak head reduction, uniqueness of weak head
normal forms, symmetry and transitivity of the algorithm and of the logical relation.
-/

#check @LambdaPi.WhStep.det
#check @LambdaPi.WhRed.whnf_unique
#check @LambdaPi.Eqv.symm
#check @LambdaPi.Eqv.trans
#check @LambdaPi.Eqv.path_ty_unique
#check @LambdaPi.LR.symm
#check @LambdaPi.LR.trans

/-! ## Towards Σ in the groupoid model (M23-GROUPOID-SIGMA, round 8)

`Start/GrpdSigma.lean`: the generic Grothendieck functoriality with its functor laws, the fibre
transformation along a base morphism, and the object and morphism parts of `Σ A B`.
-/

#check @GrpdModel.sigMap
#check @GrpdModel.sigTheta
#check @GrpdModel.sigObj
#check @GrpdModel.sigMapG

/-! ## Normal dictionary derivations (M25-TYPECLASS-SUPER-INST, round 8)

`Start/TypeClassSuperNorm.lean`: normal dictionary derivations, the termination condition
`NormalSuperFields`, and the contraction of a superclass projection of an instance dictionary.
-/

#check @TypeClass.DEntN
#check @TypeClass.DEntN.toDEnt
#check @TypeClass.DEntN.subst_closed
#check @TypeClass.NormalSuperFields
#check @TypeClass.NormalSuperFields.superField
#check @TypeClass.DEntN.supInst_contract

/-! ## Size-change termination for call graphs (M23-SIZE-CHANGE, round 8)

`Start/SizeChangeCallGraph.lean`: call graphs with a parameter set per function, multipaths along
call sequences, and the per-function closure criterion.
-/

#check @SizeChange.thread_of_idempotent_blocks
#check @SizeChange.CallGraph.SCT
#check @SizeChange.CallGraph.Criterion
#check @SizeChange.CallGraph.sct_of_criterion

/-! ## Route (ii) for λP2: CR3 at neutral applications and the two-level relation
(M29-EP-IMPREDICATIVE, round 9)

`Start/PTSRouteIITwoLevel.lean`: CR3 at neutral applications in every corner of the cube (the
round-8 equation, closed without hereditary substitution), type reducibility at λP2 kinds relative
to semantic kinds, term reducibility over skeletons recording kind skeletons, CR1–CR3 for both,
and the substitution lemma for the interpretation.
-/

#check @PureTypeSystem.RouteII.NeNW.app
#check @PureTypeSystem.RouteII.cr3_var_app
#check @PureTypeSystem.RouteII.cr3_var_app_lambdaP2
#check @PureTypeSystem.RouteII.NormNW.convType
#check @PureTypeSystem.RouteII.NeNW.weaken
#check @PureTypeSystem.RouteII.TRed
#check @PureTypeSystem.RouteII.TRed.escape
#check @PureTypeSystem.RouteII.TRed.reflect
#check @PureTypeSystem.RouteII.TRed.app
#check @PureTypeSystem.RouteII.GoodP
#check @PureTypeSystem.RouteII.GoodP.isCandN
#check @PureTypeSystem.RouteII.GoodP.var
#check @PureTypeSystem.RouteII.GoodP.tyApp
#check @PureTypeSystem.RouteII.GoodP.lam_arr
#check @PureTypeSystem.RouteII.GoodP_subst
#check @PureTypeSystem.RouteII.GoodP.tyApp_subst

/-! ## The pairing macro (M25-KCM-UNIVERSAL, round 9)

`Start/MinskyPair.lean`: comparison by simultaneous decrement and the pairing macro
`r k += Nat.pair (r i) (r j)` for `k`-counter machines.  `Start/MinskyUniversal.lean`: a fixed
universal code and the undecidability of its halting set.
-/

#check @Minsky.Macro.cmp_run
#check @Minsky.Macro.pairCode
#check @Minsky.Macro.pair_run
#check @Minsky.Universal.exists_universal_code
#check @Minsky.Universal.universal_dom_undecidable

/-! ## The fundamental lemma of the LF logical relation (M23-LF-EQUIV-COMPLETE, round 9)

`Start/LambdaPiLFFundamental.lean`: the skeleton of substituted type-level terms, related
substitutions, the fundamental lemma for the typing judgement, and reflexivity of the algorithm
on well-typed terms.
-/

#check @LambdaPi.skel_subst_typeLevel
#check @LambdaPi.RelSub
#check @LambdaPi.LR.fundamental
#check @LambdaPi.AlgEq.refl_of_typing

/-! ## The functor laws of Σ in the groupoid model (M23-GROUPOID-SIGMA, round 9)

`Start/GrpdSigmaFun.lean`: the fibre transformation along identities and composites, the functor
laws of `sigMapG`, and `SigF A B : Γ ⥤ Grpd`.
-/

#check @GrpdModel.sigTheta_id
#check @GrpdModel.sigTheta_comp
#check @GrpdModel.sigMapG_id
#check @GrpdModel.sigMapG_comp
#check @GrpdModel.SigF

/-! ## Normalization and coherence with instances of subclasses (M25-TYPECLASS-SUPER-INST,
round 9)

`Start/TypeClassSuperNormalize.lean`: congruence of reduction for parallel substitution,
normalization of dictionary derivations under `NormalSuperFields`, uniqueness of normal
dictionaries, and coherence up to β with instances of subclasses.
-/

#check @Lambda.substEnv_reduces
#check @TypeClass.DEnt.normalize_super
#check @TypeClass.SuperInstFragment
#check @TypeClass.DEntN.unique
#check @TypeClass.DEnt.conv_superInst
#check @TypeClass.coherence_unannotated_superInst

/-! ## Expansion postponement for λP2 (M29-EP-IMPREDICATIVE, round 10)

`Start/PTSErasureP2Kind.lean`: the erasure of λP2 objects into `SkP` and of kinds into `KSkP`,
with substitution, instantiation and conversion lemmas.  `Start/PTSRouteIIFundamental.lean`:
the fundamental lemma of the two-level relation for the conversion judgement of λP2,
`hsubstSort` by the identity substitution, `hsubstPi_lambdaP2` and
`lambdaP2_expansionPostponement`.
-/

#check @PureTypeSystem.ErasureP2.erP
#check @PureTypeSystem.ErasureP2.erK
#check @PureTypeSystem.ErasureP2.erP_subst
#check @PureTypeSystem.ErasureP2.erP_instantiate
#check @PureTypeSystem.ErasureP2.erK_instantiate
#check @PureTypeSystem.ErasureP2.erP_conv
#check @PureTypeSystem.ErasureP2.erK_conv
#check @PureTypeSystem.RouteII.fundamental
#check @PureTypeSystem.hsubstSort_lambdaP2
#check @PureTypeSystem.hsubstPi_lambdaP2
#check @PureTypeSystem.lambdaP2_expansionPostponement

/-! ## Two-counter undecidability for a fixed machine (M25-KCM-UNIVERSAL, round 10)

`Start/MinskyProg.lean`, `Start/MinskyProgMacros.lean`, `Start/MinskyUnpair.lean`: structured
counter programs, their compilation with completeness and soundness, macros, and the unpairing
macro.  `Start/MinskyCompile.lean`: the compiler of `Nat.Partrec.Code` and its simulation lemma.
`Start/MinskyUndecidable.lean`: the fixed machine `M_u` and `cm_halts_undecidable`.
-/

#check @Minsky.Prog.halts_iff_exec
#check @Minsky.Prog.exec_pairAdd
#check @Minsky.Prog.exec_unpairM
#check @Minsky.Prog.good_compile
#check @Minsky.Universal.M_u
#check @Minsky.Universal.M_u_halts_iff
#check @Minsky.Universal.cm_halts_undecidable
#check @Minsky.Universal.universal_dom_iff_sub

/-! ## The skeleton under raw β and η (M23-LF-EQUIV-COMPLETE, round 10)

`Start/LambdaPiLFSkelTEq.lean`.
-/

#check @LambdaPi.skel_eta
#check @LambdaPi.skel_beta_raw_counterexample
#check @LambdaPi.skel_not_betaEta_invariant

/-! ## Towards the pairing isomorphism of Σ (M23-GROUPOID-SIGMA, round 10)

`Start/GrpdSigmaPair.lean`.
-/

#check @GrpdModel.ghom_factor
#check @GrpdModel.pairObj
#check @GrpdModel.unpairObj_pairObj
#check @GrpdModel.pairObj_unpairObj
#check @GrpdModel.pairHom
#check @GrpdModel.pairHom_id

/-! ## Non-vacuity of coherence with instances of subclasses (M25-TYPECLASS-SUPER-INST, round 10)

`Start/TypeClassSuperExample.lean`.
-/

#check @TypeClass.exampleEnv_normalSuperFields
#check @TypeClass.exampleEnv_superInstFragment
#check @TypeClass.example_superInst_coherence

/-! ## Expansion postponement for coc and for the whole λ-cube (M29-EP-COC, round 11)

`Start/PTSErasureCoCOmega.lean` (the Fω interpretation over an arbitrary base and its invariance
under conversion), `Start/PTSRouteIICoC.lean` (coc candidates), `Start/PTSRouteIICoCFundamental.lean`
(the fundamental lemma), `Start/PTSExpansionCoC.lean` (the terminal statements).
-/

#check @PureTypeSystem.ErasureCoC.interpK_subst
#check @PureTypeSystem.ErasureCoC.interpK_instantiate
#check @PureTypeSystem.ErasureCoC.interpK_conv
#check @PureTypeSystem.ErasureCoC.interpK_omegaRedex
#check @PureTypeSystem.RouteIICoC.isCandC_piO
#check @PureTypeSystem.RouteIICoC.isCandC_piK
#check @PureTypeSystem.RouteIICoC.interpC_cand
#check @PureTypeSystem.RouteIICoC.fundamental
#check @PureTypeSystem.RouteIICoC.SubstOK.ids
#check @PureTypeSystem.RouteIICoC.sortFundamental_coc
#check @PureTypeSystem.hsubstSort_coc
#check @PureTypeSystem.hsubstPi_coc
#check @PureTypeSystem.coc_productNormalizationR
#check @PureTypeSystem.coc_expansionPostponement
#check @PureTypeSystem.cube_expansionPostponement_all

/-! ## Subtyping in full F<: is not computable (M25-FSUB-SUB-NONCOMPUTABLE, round 11)

`Start/FsubComputable.lean`.
-/

#check @FsubCode.primrec_var
#check @FsubCode.primrec₂_all
#check @FsubCode.primrec_goal_mk
#check @FsubCode.primrec_enc
#check @FsubCode.enc_M_u_computable
#check @FsubCode.sub_not_computable_of_enc_computable
#check @FsubCode.sub_not_computable

/-! ## TLCA problem 4: no fixed-point combinator from `B` and `M` (M20-TLCA4-BM-FIXPOINT, series V round 1)

`Start/TLCA4BMFixpoint.lean`: the trace invariant `Agree` contains weak equivalence; the
duplicated-argument sizes along the leftmost-innermost sequence of `P x` strictly increase.
-/

#check @TLCA4.Tm.agree_of_weq
#check @TLCA4.Tm.exists_ann_of_not_term
#check @TLCA4.Tm.inv_step
#check @TLCA4.Tm.q_strictMono
#check @TLCA4.Tm.not_tailEq_shift
#check @TLCA4.Tm.not_weq_iterate
#check @TLCA4.Tm.no_fixedPoint
#check @TLCA4.Tm.no_BMI_fixedPointCombinator
#check @TLCA4.Tm.no_BM_fixedPointCombinator

/-! ## Specifications with a morphism into coc (M29-EP-COC-MORPHISM, series V round 1)

`Start/PTSExpansionSNGeneric.lean` (routes (iii) and the product-normalization step for every
strongly normalizing specification), `Start/PTSExpansionCoCMorphism.lean` (`CoCMorphism`,
transport, strong normalization, instances).
-/

#check @PureTypeSystem.SNGeneric.hsubst_route3_aux
#check @PureTypeSystem.SNGeneric.hsubstNW_of_hsubstPi
#check @PureTypeSystem.SNGeneric.productNormalizationR_of_hsubst
#check @PureTypeSystem.SNGeneric.expansionPostponement_of_sortFundamental
#check @PureTypeSystem.SNGeneric.coc_expansionPostponement'
#check @PureTypeSystem.SNGeneric.NeNW.app
#check @PureTypeSystem.SNGeneric.NormNW.weaken
#check @PureTypeSystem.SNGeneric.NormNW.abstraction
#check @PureTypeSystem.SNGeneric.NormNW.product
#check @PureTypeSystem.SNGeneric.isCandC_piO
#check @PureTypeSystem.SNGeneric.isCandC_piK
#check @PureTypeSystem.SNGeneric.interpC_cand
#check @PureTypeSystem.CoCMorphism
#check @PureTypeSystem.CoCMorphism.hasType
#check @PureTypeSystem.CoCMorphism.stronglyNormalizing
#check @PureTypeSystem.CoCMorphism.expansionPostponement_iff_productNormalizationR
#check @PureTypeSystem.CoCMorphism.expansionPostponement_of_sortFundamental
#check @PureTypeSystem.CoCMorphism.cube
#check @PureTypeSystem.cube_in_cocMorphism_class
#check @PureTypeSystem.cocBox2_cocMorphism
#check @PureTypeSystem.cocBox2_not_functional
#check @PureTypeSystem.cocBox2_not_stratified
#check @PureTypeSystem.cocBox2_in_class
#check @PureTypeSystem.cocBox2_expansionPostponement_iff

/-! ## TLCA problem 23, the case `Wdep` (M29-EP, series V round 1)

`Start/PTSExpansionWdepChain.lean`: a non-normalizing `o`-type is the domain of a dependent
product of `Wdep`.
-/

#check @PureTypeSystem.BeyondPoll.Wdep_typeA_domain

/-! ## Expansion postponement through a morphism into coc (M29-EP-COC-MORPHISM-FUNDAMENTAL,
series V round 1, run 2)

`Start/PTSRouteIIMorphismFundamental.lean`: the route (ii) fundamental lemma for every
specification with a morphism into coc, hence expansion postponement for the whole class, and the
instances `cocBox2` and `cocDouble`.
-/

#check @PureTypeSystem.MorphFund.fundamental
#check @PureTypeSystem.sortFundamental_of_cocMorphism
#check @PureTypeSystem.expansionPostponement_of_cocMorphism
#check @PureTypeSystem.cocBox2_expansionPostponement
#check @PureTypeSystem.cocDouble_cocMorphism
#check @PureTypeSystem.cocDouble_axioms_not_functional
#check @PureTypeSystem.cocDouble_rules_not_functional
#check @PureTypeSystem.cocDouble_axioms_not_injective
#check @PureTypeSystem.cocDouble_not_stratified
#check @PureTypeSystem.cocDouble_expansionPostponement

/-! ## TLCA problem 4 under βη (M20-TLCA4-BETAETA, series V round 1, run 2)

`Start/TLCA4BetaEta.lean`: the translation of `B`, `M`, `I`-terms into the untyped λ-calculus,
soundness of weak equivalence for βη-conversion, and the incompatibility at `B I I = I` and at
the η-instance `B x I = x`.
-/

#check @TLCA4.toLam
#check @TLCA4.toLam_wstep
#check @TLCA4.toLam_weq
#check @TLCA4.BII_betaReduces_I
#check @TLCA4.not_weq_BII_I
#check @TLCA4.BII_incompatible
#check @TLCA4.not_agree_BII_I
#check @TLCA4.BxI_betaEtaReduces_x
#check @TLCA4.not_agree_BxI_x
#check @TLCA4.not_weq_BxI_x
#check @TLCA4.ProblemFiveOne

/-! ## Expansion postponement beyond coc: a top sort (M29-EP-TOP-MORPHISM, series V round 2, run 1)

`Start/PTSExpansionTop.lean`: `cocTop` (sorts `∗, □, Δ`), Barendregt's `λHOL`, the morphisms into
`cocTop` (`TopMorphism`) and into `CC^ω`; `λHOL` has no morphism into coc.
`Start/PTSExpansionTopSN.lean`: strong normalization of `cocTop` by kind substitution and
reduction to coc, hence of every top-morphism specification; expansion postponement for `λHOL`
(stratified) and, for every top-morphism specification, from the sort-typed fundamental lemma.
`Start/PTSExpansionTopKindFree.lean`: expansion postponement for `cocTop` in kind-free contexts.
-/

#check @PureTypeSystem.cocTop
#check @PureTypeSystem.lambdaHOL
#check @PureTypeSystem.TopMorphism
#check @PureTypeSystem.lambdaHOL_not_cocMorphism
#check @PureTypeSystem.lambdaHOL_in_top_class
#check @PureTypeSystem.CoCMorphism.toTop
#check @PureTypeSystem.TopMorphism.sort_untypable
#check @PureTypeSystem.TopMorphism.top_typed_sort
#check @PureTypeSystem.ccOmega
#check @PureTypeSystem.coc_ccOmegaMorphism
#check @PureTypeSystem.lambdaHOL_ccOmegaMorphism
#check @PureTypeSystem.TopMorphism.toCCOmega
#check @PureTypeSystem.ccOmega_not_topMorphism
#check @PureTypeSystem.TopSN.kf_coc
#check @PureTypeSystem.TopSN.kindSubst
#check @PureTypeSystem.TopSN.cocTop_stronglyNormalizing
#check @PureTypeSystem.TopMorphism.stronglyNormalizing
#check @PureTypeSystem.lambdaHOL_stronglyNormalizing
#check @PureTypeSystem.TopMorphism.expansionPostponement_of_sortFundamental
#check @PureTypeSystem.lambdaHOL_expansionPostponement
#check @PureTypeSystem.cocTop_not_stratified
#check @PureTypeSystem.TopSN.cocTop_expansionPostponement_kindFree

/-! ## TLCA problem 4 under βη: polynomials (M20-TLCA4-POLYNOMIAL, series V round 2, run 1)

`Start/TLCA4Polynomial.lean`: monomials `Bⁿ X` and polynomials `m₁ ∘ … ∘ m_k`, their λ-action,
extensional laws of the polynomial algebra, and the reduction of Problem 5.1 to polynomials
conditional on Statman's first step (`StatmanStepOne`; proved in series V round 3 run 1, below).
-/

#check @TLCA4.polyTm
#check @TLCA4.polyTm_isBMI
#check @TLCA4.polyTm_action
#check @TLCA4.bpow_action
#check @TLCA4.bpowI_action
#check @TLCA4.bpowM_action
#check @TLCA4.bpowB_action
#check @TLCA4.comm_bpowB
#check @TLCA4.comp_assoc
#check @TLCA4.statmanT_eq
#check @TLCA4.StatmanStepOne
#check @TLCA4.problemFiveOne_of_poly
#check @TLCA4.problemFiveOne_iff_poly

/-! ## Series V, round 2, run 2: skeleton variables for `cocTop`; the `B`-fragment of Statman's step

`Start/PTSExpansionTopSkel.lean` (M29-EP-TOP-SORT-FUNDAMENTAL): skeletons with variables for the
kind variables of `cocTop`; classification commutes with assigning skeletons on well-classified
expressions (`clV_ssubst`), and fails without well-classification (`clV_ssubst_fails`).
`Start/TLCA4PolyClosure.lean` (M20-TLCA4-STATMAN-STEP-ONE): extensionality for closed
`B`,`M`,`I`-terms, closure of polynomials under composition and under `B`, and Statman's first step
on the fragment `Y ::= B | M | I | B Y | B Y Z | I Y` (`polyGen_betaEta_poly`).
-/

#check @PureTypeSystem.TopSkel.appV_ssubst
#check @PureTypeSystem.TopSkel.appV_ssubst_fails
#check @PureTypeSystem.TopSkel.clV_ssubst
#check @PureTypeSystem.TopSkel.clV_ssubst_fails
#check @PureTypeSystem.TopSkel.ctxClV
#check @TLCA4.ext1_of_weq
#check @TLCA4.ext2_of_weq
#check @TLCA4.comp_poly
#check @TLCA4.B_poly
#check @TLCA4.PolyGen
#check @TLCA4.polyGen_betaEta_poly

/-! ## Series V, round 3, run 1: Statman's first step; `classifyV` for `cocTop`

`Start/TLCA4StatmanStep.lean`, `Start/TLCA4FixBridge.lean`, `Start/TLCA4StatmanLemma.lean`,
`Start/TLCA4StatmanInduction.lean`, `Start/TLCA4StatmanProof.lean` (M20-TLCA4-STATMAN-STEP-ONE,
M20-TLCA4-POLYNOMIAL): Statman's Corollary 0.1 (a weakly normal closed `B`,`M`,`I`-term is
βη-equal to a polynomial), the fixed-point bridge (a βη fixed-point combinator has a head normal
form with head `x`), Statman's Lemma 0.1 by induction on the number of head steps, Statman's first
step, and the unconditional reduction of Problem 5.1 to polynomials.
`Start/PTSExpansionTopClassify.lean`, `Start/PTSExpansionTopClassifyV.lean`
(M29-EP-TOP-SORT-FUNDAMENTAL): the classifier with skeleton variables under renaming and
substitution, `eq_box_of_conv`, and the classification `classifyV` of `cocTop` judgements.
`Start/TLCA4TUnfold.lean` (M20-TLCA4-T-NOT-FIXPOINT): the weak unfolding of Imamura's `T`.
`Start/GrpdPairComp.lean` (M23-GROUPOID-SIGMA): the composition law of the pairing and the pairing
functor `∫ B ⥤ ∫ (SigF A B)`.
-/

#check @TLCA4.wnf_betaEta_poly
#check @TLCA4.fixHeadBridge
#check @TLCA4.hnfHead_of_betaEtaConv
#check @TLCA4.hnIn_split_subst
#check @TLCA4.statmanLemmaGen
#check @TLCA4.statmanLemmaOne
#check @TLCA4.statmanStepOne
#check @TLCA4.problemFiveOne_iff_polyFiveOne
#check @PureTypeSystem.TopSkel.clV_instantiate
#check @PureTypeSystem.TopSkel.WCV_instantiate
#check @PureTypeSystem.TopSkel.eq_box_of_conv
#check @PureTypeSystem.TopSkel.kindV_cl
#check @PureTypeSystem.TopSkel.notKindV
#check @PureTypeSystem.TopSkel.kindV_conv
#check @PureTypeSystem.TopSkel.classifyFull
#check @PureTypeSystem.TopSkel.classifyV
#check @PureTypeSystem.TopSkel.clV_beta
#check @TLCA4.T_unfold
#check @TLCA4.MtA_step
#check @TLCA4.TNotFixedPoint
#check @GrpdModel.pairHom_comp
#check @GrpdModel.pairFunctor

/-! ## Series V, round 3, run 2: the fundamental lemma for `cocTop`; Σ-types in the groupoid model

`Start/PTSExpansionTopInterpV.lean`, `Start/PTSExpansionTopInterpVBeta.lean`,
`Start/PTSRouteIITopFundamental.lean` (M29-EP-TOP-SORT-FUNDAMENTAL, M29-EP-TOP-MORPHISM): the
interpretation `interpV` of `cocTop` kinds and constructors relative to a closed skeleton valuation
(substitution lemma, the kind-variable case, well-classification of the coc image, invariance under
conversion), the route (ii) fundamental lemma through a morphism into `cocTop`, the sort-typed
fundamental lemma and expansion postponement for every specification with a morphism into `cocTop`,
for `cocTop` itself, and for `cocTopTwo` (not functional, outside the coc-morphism and stratified
classes).
`Start/TLCA4PolyHead.lean` (M20-TLCA4-BETAETA): `p x` head-reduces to an abstraction when the first
monomial of `p` is `B` or `Bⁿ⁺¹ X`.
`Start/GrpdUnpair.lean`, `Start/GrpdSigmaSub.lean` (M23-GROUPOID-SIGMA): the unpairing functor, the
isomorphism `∫ B ≌ ∫ (SigF A B)`, the pairing isomorphism over the base, stability of Σ under
substitution, and `grpdSigmaStruct : Cwa.SigmaStruct grpdCwa`.
-/

#check @PureTypeSystem.TopSkel.interpV_subst
#check @PureTypeSystem.TopSkel.interpV_kindVar_cond
#check @PureTypeSystem.TopSkel.interpV_subst_kind
#check @PureTypeSystem.TopSkel.wc_toC
#check @PureTypeSystem.TopSkel.interpV_beta
#check @PureTypeSystem.TopSkel.interpV_conv
#check @PureTypeSystem.TopFund.fundamental
#check @PureTypeSystem.sortFundamental_of_topMorphism
#check @PureTypeSystem.expansionPostponement_of_topMorphism
#check @PureTypeSystem.cocTop_expansionPostponement
#check @PureTypeSystem.cocTopTwo_not_functional
#check @PureTypeSystem.cocTopTwo_not_cocMorphism
#check @PureTypeSystem.cocTopTwo_not_stratified
#check @PureTypeSystem.cocTopTwo_expansionPostponement
#check @TLCA4.polyApp_reduces_lam
#check @GrpdModel.unpairHom_comp
#check @GrpdModel.unpairFunctor
#check @GrpdModel.pairFunctor_comp_unpairFunctor
#check @GrpdModel.unpairFunctor_comp_pairFunctor
#check @GrpdModel.sigIso
#check @GrpdModel.grpdSigPair_disp
#check @GrpdModel.fibI_comp_extend
#check @GrpdModel.grpdSig_sub
#check @GrpdModel.grpdSigmaStruct

/-! ## Series V, round 4, run 1: `T` is not a βη fixed-point combinator; skeletons for `CC^ω`

`Start/TLCA4TComponents.lean`, `Start/TLCA4TGrammar.lean`, `Start/TLCA4TNotFixpoint.lean`
(M20-TLCA4-T-NOT-FIXPOINT): the components `aₙ` of the reducts of `T x`, an explicit grammar for
them closed under βη-steps, the abstraction lemma, the shape invariant `k + i = j (j + 1) / 2`
and its closure, and `T_not_fixedPoint`.
`Start/PTSExpansionCCOSkel.lean` (M29-EP-CCOMEGA): skeletons with level-indexed binders, the
`CC^ω` classifier, `clV_ssubst_level`, predicative candidate spaces, and the first failing case
(kind-level functions).
`Start/TypeClassSuperFieldExample.lean` (M25-TYPECLASS-SUPER-FIELD): an environment satisfying
`SuperField` whose superclass field is a superclass projection of an instance dictionary.
-/

#check @TLCA4.tAnf_nf
#check @TLCA4.tAnf_injective
#check @TLCA4.TComp.reduces_tAnf
#check @TLCA4.TComp.index_unique
#check @TLCA4.TComp.not_xHeaded
#check @TLCA4.TGram.step
#check @TLCA4.TComp.tGram
#check @TLCA4.TComp.abstraction
#check @TLCA4.TShape.step
#check @TLCA4.TGram.reduces_tAnf
#check @TLCA4.TShape.not_xPrefix
#check @TLCA4.T_not_fixedPoint
#check @TLCA4.T_not_fixedPoint'
#check @PureTypeSystem.CCO.Sk.ssubst_inst
#check @PureTypeSystem.CCO.clV_ssubst_level
#check @PureTypeSystem.CCO.clV_ssubst_level_fails
#check @PureTypeSystem.CCO.V
#check @PureTypeSystem.CCO.clO_beta_fails
#check @TypeClass.superEnv_superField
#check @TypeClass.superEnv_sup_inst_step

/-! ## Series V, round 4, run 2: `Q` unfolds through `T`; kind-level skeleton functions for `CC^ω`;
the `SuperField` measure and the failure of normalization

`Start/PTSExpansionCCOSkelFun.lean` (M29-EP-CCOMEGA): a stratified simply typed calculus of
skeleton terms for kind-level functions, its set-theoretic model, the substitution lemma and the
β-invariance of evaluation.
`Start/TLCA4QUnfold.lean` (M20-TLCA4-BETAETA): `Q = M ∘ M ∘ BM ∘ B ∘ B` satisfies
`Q x =βη M (T (B x))`.
`Start/TypeClassSuperFieldMeasure.lean` (M25-TYPECLASS-SUPER-FIELD): under `SuperField`, the
contraction of `sup (inst I ds)` strictly decreases the size of the elaborated term; and
`DEnt.normalize_super` is false with `NormalSuperFields` replaced by `SuperField`.
-/

#check @TLCA4.Q_unfold
#check @TLCA4.Q_weq_MT
#check @TLCA4.Q_betaEta_MT
#check @PureTypeSystem.CCO.SkF.SkT.eval_subst
#check @PureTypeSystem.CCO.SkF.SkT.eval_step
#check @PureTypeSystem.CCO.SkF.SkT.eval_steps
#check @PureTypeSystem.CCO.SkF.SkT.eval_idKind_beta
#check @TypeClass.DEnt.superMeasure_lt
#check @TypeClass.superEnv_superMeasure
#check @TypeClass.loopEnv_good
#check @TypeClass.loopEnv_superField
#check @TypeClass.loopEnv_DEntN
#check @TypeClass.loopEnv_superInstFragment
#check @TypeClass.normalize_super_superField_fails

/-! ## Series V, big round, run 1: the stages of `Q x`

`Start/TLCA4QStages.lean` (M20-TLCA4-Q-NOT-FIXPOINT): the components `Aₙ[y]` for an arbitrary
argument `y`, and the weak head reduction `Q x →w x^{tri n} (M Aₙ₊₁[B x] R)` with the tail
`R = M A₀[B x]` carried unchanged (`tri n = n (n + 1) / 2`).  `Start/TLCA4QComponents.lean`: the
normal forms `ãₙ` of the components `Aₙ[B x]` (normality, injectivity, `Aₙ[B x] →β ãₙ`).
`Q_not_fixedPoint` is not proved.
-/

#check @TLCA4.tAy_app
#check @TLCA4.MtAy_step
#check @TLCA4.iterT_Bx_app
#check @TLCA4.MtAy_tail_step
#check @TLCA4.tT_Bx_reduces_qTail
#check @TLCA4.Q_stage
#check @TLCA4.Q_stage_betaEta
#check @TLCA4.tAnfQ_nf
#check @TLCA4.tAnfQ_injective
#check @TLCA4.Bx_tAnfQ_reduces
#check @TLCA4.tAy_Bx_reduces_tAnfQ

/-! ## Series V, big round, run 2: `x`-chains over an arbitrary base

`Start/TLCA4XChain.lean` (M20-TLCA4-Q-NOT-FIXPOINT): the `x`-level constructors of `TGram`
(`B x P`, `bxPre x P`, `λc. xᵐ (P c)`) over an arbitrary indexed base family, closed under βη
whenever the base is (`XC.step`, `XC.reduces`); `TGram` itself is an instance (`TGram.xcBase`).
`Q_not_fixedPoint` is not proved.
-/

#check @TLCA4.XC.step
#check @TLCA4.XC.reduces
#check @TLCA4.XC.lam_xPow
#check @TLCA4.XCBase.of_closed
#check @TLCA4.TGram.xcBase

/-! ## Series V, big round, run 2: environment-based classifiers for `CC^ω`

`Start/PTSExpansionCCOClF.lean` (M29-EP-CCOMEGA): the classifier `clF D ρ M` of expressions
relative to an environment of classes, for any class type and combinators (`ClfData`); the binder
combinators receive the class of the body as a function of the class of the bound variable.  The
substitution lemma `clF_subst`, its instance `clF_instantiate` (the semantic form of
`CCO.clF_subst`) and root β-invariance from the β-law of the combinators (`clF_beta_of`).  The
concrete class type for `CC^ω` is not given.
-/

#check @PureTypeSystem.CCO.clF_rename
#check @PureTypeSystem.CCO.clF_subst
#check @PureTypeSystem.CCO.clF_instantiate
#check @PureTypeSystem.CCO.clF_beta_of
#check @PureTypeSystem.CCO.clF_beta

/-! ## Series V, big round, run 3: the reducts of `B y` and `B y q` for `y = B x`

`Start/TLCA4YComponents.lean` (M20-TLCA4-Q-NOT-FIXPOINT): the `y`-level analogues of `BxR` and
`BxqR` for the components of `Q x` (`y = B x`): the five reducts of `B (B x)` (`ByR`) and the eight
reducts of `B (B x) q` (`ByqR`), closed under βη (`ByR.step`, `ByqR.step`).  `Q_not_fixedPoint` is
not proved.
-/

#check @TLCA4.ByR.step
#check @TLCA4.ByqR.step
#check @TLCA4.ByR.reduces
#check @TLCA4.ByqR.reduces
#check @TLCA4.ByR.lift
#check @TLCA4.ByqR.ne_var
#check @TLCA4.ByR.of_reduces

/-! ## Series V, big round, run 3: a grammar for the components of `Q x`

`Start/TLCA4YGrammar.lean` (M20-TLCA4-Q-NOT-FIXPOINT): the mutual grammar `YG` / `YC` / `YBase`
(`TGram` with `x`-prefixes replaced by `x`-chains and `BxR`, `BxqR` by `ByR`, `ByqR`), closed under
βη (`YG.step`, `YC.step`, `YBase.step`, `YG.reduces`), containing the components `Aᵢ[B x]` of
`Q x` at index `i` (`YG.of_tAy`) and all their reducts (`YG.of_reduces`).
`Q_not_fixedPoint` is not proved.
-/

#check @TLCA4.YG.step
#check @TLCA4.YC.step
#check @TLCA4.YBase.step
#check @TLCA4.YG.reduces
#check @TLCA4.YG.of_tAy
#check @TLCA4.YG.of_reduces

/-! ## Series V, big round, run 3: the index of a component of `Q x` is unique

`Start/TLCA4YIndex.lean` (M20-TLCA4-Q-NOT-FIXPOINT): every member of `YG x i` βη-reduces to the
normal form `ãᵢ` of `Aᵢ[B x]` (`YG.reduces_tAnfQ`, with `YC.reduces_chainNf`,
`YBase.reduces_chainNf`), so the index is unique (`YG.index_unique`).  `Q_not_fixedPoint` is not
proved.
-/

#check @TLCA4.ByR.to_byl3
#check @TLCA4.ByqR.to_bym3
#check @TLCA4.YG.reduces_tAnfQ
#check @TLCA4.YC.reduces_chainNf
#check @TLCA4.YBase.reduces_chainNf
#check @TLCA4.YG.index_unique

/-! ## Series V, big round, run 3: `Q` is not a βη fixed-point combinator

`Start/TLCA4QNotFixpoint.lean` (M20-TLCA4-Q-NOT-FIXPOINT): the reducts of `Q x` keep the shape
`xᵏ (H ρ)` with `H` an integer-height `x`-chain over a core `P Q` / `M Q` of components and the
conservation law `k + d + i = tri j` stored in the base (`QShape`, `QShape.step`); the conserved
quantity is determined by the chain (`ZC.unique`), so a term and its `x`-prefix cannot both have
the shape, and by Church–Rosser `Q = M ∘ M ∘ (B M) ∘ B ∘ B` is not a βη fixed-point combinator
(`Q_not_fixedPoint`).
-/

#check @TLCA4.ByqR.subst
#check @TLCA4.ZC.step
#check @TLCA4.YC.subst
#check @TLCA4.QBase.zcBase
#check @TLCA4.QShape.step
#check @TLCA4.ZC.unique
#check @TLCA4.QShape.not_xPrefix
#check @TLCA4.Q_not_fixedPoint

/-! ## Series V, big round, run 3: the β-law of a classifier needs a domain restriction

`Start/PTSExpansionCCOClFLimit.lean` (M29-EP-CCOMEGA): if the combinators of an environment-based
classifier satisfied the β-law for every class and every function `C → C`, the class type would
have at most one element (`ClfData.subsingleton_of_beta`, a diagonal argument), so the β-law of a
`CC^ω` classifier can only hold on well-classified arguments.  The concrete classifier is not
given (item B1 blocked; see the evidence note).
-/

#check @PureTypeSystem.CCO.ClfData.subsingleton_of_beta
#check @PureTypeSystem.CCO.ClfData.not_beta_of_ne

/-! ## Series V, big round, run 3: the length-7 candidates

`Start/TLCA4Candidates.lean` (M20-TLCA4-BETAETA): the twelve length-7 hits of the spine search as
polynomials; six factor through `T` (`factor_T`: `(C ∘ T ∘ F) x =w C (T (F x))`): `hit1 = M∘M∘B∘T∘B`,
`hit2 = M∘Q∘B`, `hit3 = M∘T∘BM∘BB∘B`, `hit4 = M∘T∘B²M∘BB∘B`, `hit11 = T∘T∘B`, `hit12 = M∘BM∘T∘B∘B`;
the other six (`hit5`–`hit10`) have no factor `T`.
-/

#check @TLCA4.factor_T
#check @TLCA4.hit1_weq
#check @TLCA4.hit2_weq_Q
#check @TLCA4.hit3_weq
#check @TLCA4.hit4_weq
#check @TLCA4.hit11_weq_TT
#check @TLCA4.hit12_weq
#check @TLCA4.hit5_weq

/-! ## Series V, big round, run 3: head forms under `SuperField`

`Start/TypeClassSuperFieldHead.lean` (M25-TYPECLASS-SUPER-FIELD): if every instance satisfies
`SuperField`, every elaborated dictionary reduces, without increasing its size, to a head form (a
projection chain over a hypothesis, or an instance applied to context dictionaries).
-/

#check @TypeClass.DEnt.headForm
#check @TypeClass.DEntH.toDEnt
#check @TypeClass.DEntHyp.unique
#check @TypeClass.DEntHyp.not_instHead

/-! ## Series V, big round, run 4: coherence under `SuperField`

`Start/TypeClassSuperFieldCoh.lean` (M25-TYPECLASS-SUPER-FIELD): in a `SuperInstFragment` whose
instances all satisfy `SuperField`, any two dictionaries for one constraint are β-convertible,
and coherence of the unannotated elaboration holds, without normal derivations.
-/

#check @TypeClass.conv_substEnv_of_size
#check @TypeClass.DEnt.conv_superField
#check @TypeClass.AElab.conv_superField
#check @TypeClass.coherence_unannotated_superField
#check @TypeClass.loopEnv_conv_eqBase

/-! ## Series V, big round, run 4: monomials `Bⁿ I` are βη-units

`Start/TLCA4PolyIdentity.lean` (M20-TLCA4-BETAETA, item A3): under βη, `Bⁿ I` is `I` and a unit
for `∘`; a βη fixed-point polynomial can be chosen without monomials of base `I`.
-/

#check @TLCA4.bpowI_betaEta
#check @TLCA4.polyTm_headI_betaEta
#check @TLCA4.polyTm_lastI_betaEta
#check @TLCA4.polyL_filter_noI
#check @TLCA4.var_not_betaEtaConv_selfApp
#check @TLCA4.polyFiveOne_noI
#check @TLCA4.BENormal
#check @TLCA4.not_fixedPoint_of_normal
#check @TLCA4.poly_not_fixedPoint_of_normal

/-! ## Series V, big round, run 5: the βη head-arity invariant and the arguments of a fixed point

`Start/TLCA4HeadArity.lean`, `Start/TLCA4HeadArgs.lean`, `Start/TLCA4FirstMono.lean`,
`Start/TLCA4HeadM.lean` and `Start/TLCA4SecondMono.lean` (M20-TLCA4-BETAETA, item A3): βη-convertible free-headed head normal forms have the same head and
the same arity difference, and (with the same number of binders) pointwise βη-convertible
arguments.  Hence `Y x =βη x (Y x)` forces every head normal form of `Y x` to be
`λz₁ … z_k. x (Y x)↑ z₁ … z_k` up to βη in the arguments.  Consequences: no monomial is a βη
fixed-point combinator, and the first monomial of a βη fixed-point polynomial is `M` (base `M` by
a variable-pairing invariant, exponent `0` by occurrence counting in the λI-calculus), and the
second monomial is `B`, `M` or `B M`.
-/

#check @TLCA4.HSp.betaEtaConv
#check @TLCA4.fixedPoint_hsp
#check @TLCA4.not_fixedPoint_of_hsp
#check @TLCA4.RForm.betaEtaReduces
#check @TLCA4.lamK_spn_betaEtaConv
#check @TLCA4.fixedPoint_args
#check @TLCA4.fixedPoint_firstArg_hsp
#check @TLCA4.bM_not_fixedPoint
#check @TLCA4.mono_not_fixedPoint
#check @TLCA4.polyFiveOne_two
#check @TLCA4.GY.betaEtaReduces
#check @TLCA4.headB_not_fixedPoint
#check @TLCA4.polyFiveOne_head_baseM
#check @TLCA4.occL_subst
#check @TLCA4.LamI.betaEtaReduces
#check @TLCA4.headBM_not_fixedPoint
#check @TLCA4.polyFiveOne_head_M
#check @TLCA4.secondBB_not_fixedPoint
#check @TLCA4.secondBM_not_fixedPoint
#check @TLCA4.polyFiveOne_second

/-! ## Series V, big round, run 6: the third monomial of a βη fixed-point polynomial

`Start/TLCA4ThirdMono.lean` (M20-TLCA4-BETAETA, item A3): the variable-pairing invariant,
occurrence counting in the λI-calculus and an arity comparison through the head-arity invariant
exclude every third monomial except: `(m₂, m₃) = (B, M)`, or `m₂ ∈ {M, B M}` and
`m₃ ∈ {B, B B, M, B M, B² M}`; no two-monomial polynomial and not `M ∘ B ∘ M` is a fixed point;
in the branch `M ∘ B ∘ M ∘ m₄ ∘ …`, `m₄ ∈ {B, M, B M}`.
-/

#check @TLCA4.arity_contra
#check @TLCA4.polyMB_not_fixedPoint
#check @TLCA4.polyMM_not_fixedPoint
#check @TLCA4.polyMBM_not_fixedPoint
#check @TLCA4.polyMBM'_not_fixedPoint
#check @TLCA4.thirdB_B_not_fixedPoint
#check @TLCA4.thirdB_BB_not_fixedPoint
#check @TLCA4.thirdB_BM_not_fixedPoint
#check @TLCA4.thirdM_BB_not_fixedPoint
#check @TLCA4.thirdM_BM_not_fixedPoint
#check @TLCA4.polyFiveOne_third
#check @TLCA4.fourthBM_B1_not_fixedPoint
#check @TLCA4.fourthBM_BB_not_fixedPoint
#check @TLCA4.fourthBM_BM_not_fixedPoint
#check @TLCA4.fixedPoint_BM_fourth
#check @TLCA4.polyFiveOne_fourth

/-! ## Series V, big round, run 6: a uniform prefix bound

`Start/TLCA4PrefixBound.lean` (M20-TLCA4-BETAETA, item A3): if `P x z⃗ =w m w a⃗ z⃗` with `w`, `a⃗`
free of the fresh variables and `P` is a βη fixed-point combinator, then `m = Bⁿ B` with
`n < |a⃗|` or `m = Bⁿ M` with `n ≤ |a⃗|`; applied to the fourth monomial of the branches
`M ∘ {M, B M} ∘ {B, M, B M, B² M} ∘ m₄ ∘ …`.
-/

#check @TLCA4.prefix_BB_contra
#check @TLCA4.prefix_BM_contra
#check @TLCA4.prefix_bound
#check @TLCA4.secondM_unfold_cons
#check @TLCA4.fixedPoint_M_fourth

/-! ## Series V, big round, run 7: the argument-count automaton

`Start/TLCA4Automaton.lean` (M20-TLCA4-BETAETA, item A3): `prefix_bound` carried along the whole
polynomial as an invariant on the number `L` of fresh-variable-free arguments (`Unf`): `Bⁿ M`
needs `n ≤ L` (then `L + 1`), `Bⁿ B` needs `n + 2 ≤ L` (then `L - 1`) or is the escape `n + 1 = L`;
the last monomial is `B` or `B B` with `L = 2` (`unf_end`). Hence `polyFiveOne_adm`: a fixed-point
polynomial `M ∘ m₂ ∘ … ∘ m_k` has an admissible tail (`Adm 1 m₂ [m₃, …, m_k]`).
-/

#check @TLCA4.Unf
#check @TLCA4.Adm
#check @TLCA4.actM_args
#check @TLCA4.actB_args
#check @TLCA4.unf_step
#check @TLCA4.unf_end
#check @TLCA4.unf_adm
#check @TLCA4.polyFiveOne_adm
#check @TLCA4.adm_zero
#check @TLCA4.adm_T
#check @TLCA4.adm_Q

/-! `Start/TLCA4Escape.lean`: one step past the escape. If `P x z₁ z⃗ =w m w a⃗ (f z₁) z⃗`, the
pairing/occurrence contradictions on the later fresh arguments give `m = Bⁿ B` or `Bⁿ M` with
`n ≤ |a⃗|` (`wrap_bound`); so after an escape at argument count `L` the next monomial has
`n ≤ L - 1` (`unf_escape_next`). -/

#check @TLCA4.wrap_BB_contra
#check @TLCA4.wrap_BM_contra
#check @TLCA4.wrap_bound
#check @TLCA4.unf_escape_next

/-! `Start/TLCA4Hit5Stages.lean` and `Start/TLCA4Hit5Components.lean` (series V, big round, run 8):
the first length-7 hit without a factor `T`, `hit5 = M∘M∘BM∘BB∘BM∘B∘B`. With `u = B (B x)`,
`w = BB (BM u)`, `s = BM w`: `hit5 x →w x^{tri n} (s (uⁿ s) Wₙ)` (`hit5_stage`), the stage pattern
of `T` and `Q`; the components `uⁿ s` βη-reduce to the normal forms
`bₙ = λac. xⁿ⁺¹ (a U (λd. x (a U (c d))))` (`h5A_reduces`), so their index is unique
(`h5A_index_unique`). -/

#check @TLCA4.h5_stage_step
#check @TLCA4.hit5_stage
#check @TLCA4.hit5_stage_weq
#check @TLCA4.hit5_stage_betaEta
#check @TLCA4.h5nf_nf
#check @TLCA4.h5nf_injective
#check @TLCA4.Bx_h5nf_reduces
#check @TLCA4.h5s_reduces
#check @TLCA4.h5A_reduces
#check @TLCA4.h5A_index_unique

/-! `Start/TLCA4HitClasses.lean` (series V, big round, run 8): the tails `B ∘ BB ∘ B` and
`B²B ∘ B ∘ B` both βη-reduce, at `x`, to `λpqbc. x (p q (b c))`, so `hit6 x =βη hit7 x` and
`hit8 x =βη hit9 x`: the six hits without a factor `T` form at most four βη-classes. -/

#check @TLCA4.f6_red
#check @TLCA4.f7_red
#check @TLCA4.polyOf_conv_of_tails
#check @TLCA4.hit6_conv_hit7
#check @TLCA4.hit8_conv_hit9

/-! `Start/TLCA4StageGen.lean` (series V, big round, run 8): a generic stage lemma for
`M (M s)` with `s A W →w x (A (g A) W')` and `g A Z W →w x (A Z W')`: `M (M s) →w x^{tri n}
(s (gⁿ s) W)` (`stage_gen`); instances Q, hit5, hit6, hit8 (`Q_stage_gen`, `hit6_stage`,
`hit8_stage`). -/

#check @TLCA4.stage_step_gen
#check @TLCA4.stage_gen
#check @TLCA4.hit5_stageS
#check @TLCA4.hit5_stageG
#check @TLCA4.hit6_stage
#check @TLCA4.hit8_stage
#check @TLCA4.Q_stage_gen

/-! `Start/TLCA4TailShape.lean` (series V, big round, run 9): the generic shape argument with
arbitrary tails (chains `TC` with tail transformers, hypotheses `TailCores` on a core family);
`not_fixedPoint_of_ashape`; instance for `Q` (`QBase.tailCores`, `Q_not_fixedPoint_of_ashape`). -/

#check @TLCA4.TC.step
#check @TLCA4.AShape.step
#check @TLCA4.TC.unique
#check @TLCA4.AShape.not_xPrefix
#check @TLCA4.not_fixedPoint_of_ashape
#check @TLCA4.QBase.tailCores
#check @TLCA4.Q_not_fixedPoint_of_ashape

/-! `Start/TLCA4TailW.lean` (series V, big round, run 9): the reducts of `B C` for a chain `C`
(two-argument chains `TW`: `B C`, `λbc. xᵐ (C' T)`, `λb. C`), closed under βη (`TW.step`); firing
one on any argument gives a chain of the same height (`TW.fire`). -/

#check @TLCA4.TW.step
#check @TLCA4.TW.reduces
#check @TLCA4.TW.fire

/-! `Start/TLCA4TailRestrict.lean` (series V, big round, run 9): chains are monotone in the base
(`TC.mono`, `TW.mono`), and every base member used in a chain is no larger than it
(`TC.restrict`; strictly smaller for two-argument chains, `TW.restrict`), for closure proofs by
strong induction on the size of a core; a chain over a union of bases uses one of them
(`TC.exists_level`, `TW.exists_level`); `TC.step2`, `TW.step2`: the closure lemmas with two bases. -/

#check @TLCA4.nodes_xPow_le
#check @TLCA4.TC.mono
#check @TLCA4.TC.restrict
#check @TLCA4.TW.mono
#check @TLCA4.TW.restrict
#check @TLCA4.TC.exists_level
#check @TLCA4.TW.exists_level
#check @TLCA4.TC.step2
#check @TLCA4.TW.step2

/-! `Start/TLCA4TailExt.lean` (series V, big round, run 9): the extension `Ext core x` of a core
family by the heads `M W` and `W Y` with `W ∈ TW` over the family itself, defined by levels
(`ExtL`); it is closed under βη whenever the cores are (`Ext.step`); a two-argument chain
determines the conserved quantity (`TW.unique`). -/

#check @TLCA4.ExtL.not_lam
#check @TLCA4.ExtL.step
#check @TLCA4.Ext.step
#check @TLCA4.Ext.not_lam
#check @TLCA4.TW.unique

/-! `Start/TLCA4Hit5W.lean` (series V, big round, run 10): the `w`-layer of `hit5`.  Chains with
arbitrary tails are stable under lifting (`TC.lift`, `TC.step_liftB`); the reducts of
`w = B B v` form the βη-closed grammar `WR` (`B B V`, `(λbc. B (b c)) V`, `(λbcyz. b c (y z)) V`,
`λq. W` with `W ∈ WqR`: `B Vq` or `λb. C` with `Vq`, `C` chains of height `1` over the cores of
`Q`); `w` itself is in it (`WR.of_h5w`). -/

#check @TLCA4.TC.lift
#check @TLCA4.TC.step_liftB
#check @TLCA4.YC.toTC
#check @TLCA4.WqR.step
#check @TLCA4.WR.step
#check @TLCA4.WR.reduces
#check @TLCA4.WR.of_h5w
#check @TLCA4.WR.of_reduces

/-! `Start/TLCA4Hit5S.lean` (series V, big round, run 10): the `s`-layer of `hit5`.  Firing a
lifted chain gives a chain over the base (`TC.subst_liftB`); the reducts of `W q` (`WqF`), the
bodies `M Wq`, `Wq Y` and height-`1` chains under `q` (`SqR`), and the reducts of `s = B M w`
(`SR`, with the η-contracta) are closed under βη; `s` is in the grammar (`SR.of_h5s`). -/

#check @TLCA4.TC.subst_liftB
#check @TLCA4.WqF.step
#check @TLCA4.SqR.step
#check @TLCA4.SR.step
#check @TLCA4.SR.reduces
#check @TLCA4.SR.of_h5s
#check @TLCA4.SR.of_reduces

/-! `Start/TLCA4Hit5TW.lean` (big round 2, run 1, item A1): the `w`- and `s`-layers of `hit5`
with bodies in `TW` (`WT`, `WqT`, `SqT`, `ST`, closed under βη, `s` in the grammar), and the
generic substitution of a term for `q` in a chain (`TC.subst_gen`) or a two-argument chain
(`TW.subst_gen`) under `q`. -/

#check @TLCA4.TC.subst_gen
#check @TLCA4.TW.subst_gen
#check @TLCA4.WT.step
#check @TLCA4.ST.step
#check @TLCA4.ST.of_h5s

/-! `Start/TLCA4Hit5Grammar.lean` (big round 2, run 1, item A1): the components `uⁿ s` of the
stages of `hit5` (`HG`, with chains `HC` with arbitrary tails under `q` and cores `HB`) are closed
under βη (`HG.step`), and `uⁿ s` is in the grammar at index `n` (`HG.of_h5A`). -/

#check @TLCA4.HG.step
#check @TLCA4.HC.step
#check @TLCA4.HB.step
#check @TLCA4.HG.of_h5A
#check @TLCA4.HG.of_reduces

/-! `Start/TLCA4Hit5Core.lean` (big round 2, run 1, item A1): the cores `H5Core` of `hit5`;
`H5Core.step` (the first missing lemma of item A1 at the start of big round 2: every βη-step of a
core is a chain over `Ext (H5Core x) x K`), `H5Ext.step` (closure of the extension), and the
reduction of `hit5_not_fixedPoint` to the `TailCores` hypotheses of the extension
(`hit5_not_fixedPoint_of_tailCores`). -/

#check @TLCA4.HC.substH
#check @TLCA4.H5Core.step
#check @TLCA4.H5Ext.step
#check @TLCA4.hit5_reduces_shape
#check @TLCA4.hit5_not_fixedPoint_of_tailCores

/-! `Start/TLCA4Hit5Index.lean` (big round 2, run 3, item A1): the βη-invariant `x`-depth
(`XDepth x a k N`: `N =βη xᵏ M` with `M` neutral with head `a`, unique for `a ≠ x`); every component
`P` of index `i` of `hit5` satisfies `P a b =βη x^{i+1} (a …)` (`HG.xd`, through the `v`-, `w`- and
`s`-layers and chains with arbitrary tails), hence **the index of a component is unique**
(`HG.index_unique`), the first step towards the `unique` field of `TailCores (Ext (H5Core x) x) x`. -/

#check @TLCA4.XDepth.unique
#check @TLCA4.ByR.conv
#check @TLCA4.TW.xd
#check @TLCA4.HG.xd
#check @TLCA4.HG.index_unique
#check @TLCA4.HG.not_lamM

/-! `Start/TLCA4Hit5QFree.lean` (big round 2, run 3, item A1): `q` occurs free in every chain under
`q` of the `hit5` grammar (`HC.freeIn0`, `SqT.freeIn0`, `TW.freeIn0`), and never in a lifted term
(`not_freeIn_lift`). -/

#check @TLCA4.not_freeIn_lift
#check @TLCA4.TW.freeIn0
#check @TLCA4.HC.freeIn0

/-! `Start/TLCA4Hit5Sep.lean` (big round 2, run 3, item A1): no `w`-reduct is `B`, `B M`, a reduct of
`B M` or of `B (B x)` (`WT.not_byR`), so no component of `hit5` is `W Q` with `W` a `w`-reduct
(`WT.not_HG_app`). -/

#check @TLCA4.WT.not_byR
#check @TLCA4.WT.not_HG_app
#check @TLCA4.WqT.not_lift
#check @TLCA4.TW.not_HG

/-! `Start/TLCA4Hit5Fields.lean` (big round 2, run 3, item A1): the syntactic fields `ne_var`,
`ne_bx`, `ne_bx1` of `TailCores (Ext (H5Core x) x) x`; only `unique` remains. -/

#check @TLCA4.HG.not_bxPre
#check @TLCA4.H5Ext.ne_var
#check @TLCA4.H5Ext.ne_bx
#check @TLCA4.H5Ext.ne_bx1

/-! `Start/TLCA4Hit5NotFixpoint.lean` (big round 2, run 3, item A1): the `unique` field
(`H5Ext.unique`), so `TailCores (Ext (H5Core x) x) x` holds, and `hit5` is not a βη fixed-point
combinator (`hit5_not_fixedPoint`). -/

#check @TLCA4.H5Ext.unique
#check @TLCA4.H5Ext.tailCores
#check @TLCA4.hit5_not_fixedPoint

/-! `Start/LambdaPiLFTEqTypeLevelCounter.lean` (big round 2, run 1, item W2): the first missing
lemma of `M23-LF-EQUIV-COMPLETE`, `TEq.typeLevel`, is false: in a well-formed context the
declarative βη-equality derives `F (c (λy. g y)) ≡ F (c g) : ∗` while `F (c g)` has no type under
β-typing. -/

#check @LambdaPi.tc_N_untyped
#check @LambdaPi.teq_typeLevel_counterexample

/-! `Start/CbvStateWord.lean` (big round 2, run 1, item W3): a prefix-free binary encoding of the
states of the CEK machine (codes by `Lambda.sizeBits`, nested environments of closures, frames,
continuations), injective (`CEK.stateBits_injective`); the first exit criterion of
`M25-CBV-STEP-PROG`. -/

#check @CEK.envBits_append_inj
#check @CEK.stackBits_append_inj
#check @CEK.stateBits_injective

/-! `Start/LazyStateWord.lean` (big round 2, run 1, item W3): a prefix-free binary encoding of the
states of the lazy machine (code, environment of addresses, argument and update frames, heap of
thunk, hole and value cells), injective (`Lazy.lstateBits_injective`); the first exit criterion
of `M25-CBNEED-STEP-PROG`. -/

#check @Lazy.listBits_append_inj
#check @Lazy.cellBits_append_inj
#check @Lazy.lstateBits_injective

/-! `Start/CbvStepFn.lean` (big round 2, run 1, item W3): the CEK transition relation as a step
function (`CEK.stepFn`, exact: `CEK.stepFn_eq_some_iff`, `CEK.stepFn_eq_none_iff`), the form an
abstract machine of `Start/SpaceCompile.lean` needs. -/

#check @CEK.stepFn_eq_some_iff
#check @CEK.stepFn_eq_none_iff

/-! `Start/LazyStepFn.lean` (big round 2, run 1, item W3): the transitions of the lazy machine as a
step function (`Lazy.lstepFn`, exact: `Lazy.lstepFn_eq_some_iff`, `Lazy.lstepFn_eq_none_iff`). -/

#check @Lazy.lstepFn_eq_some_iff
#check @Lazy.lstepFn_eq_none_iff

/-! `Start/CbvAbsMachine.lean` (big round 2, run 1, item W3): the CEK machine as an abstract machine
of the space model (`CEK.absMachine`), whose reachable states are exactly the CEK run states
(`CEK.absMachine_reaches_iff`). -/

#check @CEK.absMachine_reaches_iff

/-! `Start/LazyAbsMachine.lean` (big round 2, run 1, item W3): the lazy machine as an abstract
machine of the space model (`Lazy.labsMachine`), whose reachable states are exactly the lazy run
states (`Lazy.labsMachine_reaches_iff`). -/

#check @Lazy.labsMachine_reaches_iff

/-! `Start/PTSExpansionCCOCodes.lean` (big round 2, run 2, item B1, M29-EP-CCOMEGA): a concrete
set-theoretic classifier `ccoD : ClfData ZFSet` for `CC^ω` — kind-level functions are graphs,
products are sets of dependent functions, `Type ℓ` is classified by the von Neumann stage
`cU ℓ = V_(ω·(ℓ+1))` (`cU_mem_succ`, `cU_mono`) and `Prop` by `𝒫 {∅}` (`propC_mem_cU`).  With the
well-classification predicate `ClfWC`, the classifier is invariant under well-classified root
β-steps (`CCO.ccoClf_beta`), and well-classification is stable under substitution and β
(`ClfWC_subst`, `ClfWC.beta`). -/

#check @PureTypeSystem.CCO.ccoClf_beta
#check @PureTypeSystem.CCO.zfApp_zfLam
#check @PureTypeSystem.CCO.zfLam_mem_zfPi
#check @PureTypeSystem.CCO.cU_mem_succ
#check @PureTypeSystem.CCO.propC_mem_cU
#check @PureTypeSystem.CCO.ClfWC_subst
#check @PureTypeSystem.CCO.ClfWC.beta
#check @PureTypeSystem.CCO.depKind_wc
#check @PureTypeSystem.CCO.zfPi_mem_cU_zero
#check @PureTypeSystem.CCO.zfPi_not_mem_propC

/-! `Start/MartinLofJoin.lean` (big round 2, run 2, item W9, M24-VAN-LAMBALGEN): taking every second
bit preserves the fair-coin measure (`Lambda.map_halfSeq_cantorMeasure`), so a test pulls back along
it (`Lambda.MLTest.half`), and both halves of a Martin-Löf random join are Martin-Löf random
(`Lambda.MLRandom.join_left`, `Lambda.MLRandom.join_right`); relativized tests `Lambda.MLTestRel`
(matrix computable in the oracle) and `Lambda.MLRandomRel`. -/

#check @Lambda.map_halfSeq_cantorMeasure
#check @Lambda.MLRandom.join_left
#check @Lambda.MLRandom.join_right
#check @Lambda.MLRandomRel.mlRandom

#check @KC.omegaSeq_not_computable


/-! `Start/ModalGL.lean` (big round 2, run 2, item W13, M24-GL): the provability logic GL as a
Hilbert system (`ModalGL.Provable`: classical propositional axioms, `K`, Löb's axiom, modus ponens,
necessitation) with Kripke semantics (`ModalGL.Forces`); **Kripke soundness** for finite,
transitive, irreflexive frames (`ModalGL.sound`, via `ModalGL.loeb_valid`), hence consistency and
the unprovability of `□⊥ → ⊥`. -/

#check @ModalGL.sound
#check @ModalGL.sound_of_wf
#check @ModalGL.loeb_frame_iff
#check @ModalGL.Provable.four
#check @ModalGL.Der.loeb_rule
#check @ModalGL.lindenbaum
#check @ModalGL.loeb_valid
#check @ModalGL.consistent
#check @ModalGL.not_provable_reflection

/-! `Start/ModalGLComplete.lean` (big round 2, run 3, item W13, M24-GL): **completeness of GL** for
finite, transitive, irreflexive Kripke frames, through the finite canonical model on the
subformulas of the formula (`ModalGL.CanWorld`, `ModalGL.truth`, `ModalGL.complete`); with
soundness, `ModalGL.provable_iff_valid`. -/

#check @ModalGL.truth
#check @ModalGL.complete
#check @ModalGL.provable_iff_valid

/-! `Start/TLCA4StageIndex.lean` (big round 2, item A2; run 5, rebuilt in run 6): for any stage pattern the components `gⁿ s` are pairwise βη-distinct (`stage_index_unique`), with instances for `hit5`, `hit6` and `hit8`. -/

#check @TLCA4.stage_index_unique
#check @TLCA4.hit5_comp_index_unique
#check @TLCA4.hit6_comp_index_unique
#check @TLCA4.hit8_comp_index_unique

/-! `Start/TLCA4NfGrammar.lean` (big round 2, item A2; run 5, rebuilt in run 6): the grammar `NG` of normalized stage components, closed under βη (`NG.step`); the explicit stage shape `nfStage` is a component of index `0` (`nfStage_NG`). -/

#check @TLCA4.NG.step
#check @TLCA4.NG.reduces
#check @TLCA4.nfStage_NG

/-! `Start/TLCA4NfCores.lean` (big round 2, item A2; run 5, rebuilt in run 6): the index of a normalized component is unique (`NG.index_unique`), the top-level cores `P Q` satisfy `TailCores` (`NCore.tailCores`), hence `not_fixedPoint_of_nf`: if `L →βη S S ρ` with `S` a component of index `0`, then `L` is not βη-convertible to `x L`. -/

#check @TLCA4.NG.index_unique
#check @TLCA4.NCore.step
#check @TLCA4.NCore.tailCores
#check @TLCA4.not_fixedPoint_of_nf

/-! `Start/TLCA4Hit6NotFixpoint.lean` (big round 2, item A2; run 5, rebuilt in run 6): the step terms of `hit6` and `hit8` reduce to components of index `0` (`sComp_of_qG`), so `hit6`, `hit8`, and through `hit6_conv_hit7`, `hit8_conv_hit9` also `hit7`, `hit9`, are not βη fixed-point combinators. -/

#check @TLCA4.sComp_of_qG
#check @TLCA4.hit6_not_fixedPoint
#check @TLCA4.hit7_not_fixedPoint
#check @TLCA4.hit8_not_fixedPoint
#check @TLCA4.hit9_not_fixedPoint

/-! `Start/TLCA4Hit10NotFixpoint.lean` (big round 2, item A3; run 5, rebuilt in run 6): `hit10 x = M (M s)` with `s →βη s₁₀`, a component of index `0`, so `hit10` is not a βη fixed-point combinator (`hit10_not_fixedPoint`). -/

#check @TLCA4.h10s_red
#check @TLCA4.s10nf_NG
#check @TLCA4.hit10_not_fixedPoint

/-! `Start/TLCA4StageNf.lean` (big round 2, item A5; run 5, rebuilt in run 6): the parametric theorem `not_fixedPoint_of_MM_nfStage`: if `L →βη M (M s)` and `s →βη nfStage x T T'`, then `L` is not βη-convertible to `x L`; `hit5` again through it (`hit5_not_fixedPoint_nf`). -/

#check @TLCA4.not_fixedPoint_of_MM_nfStage
#check @TLCA4.hit5_not_fixedPoint_nf

/-! `Start/TLCA4NfStageK.lean` (M20-TLCA4-NFSTAGE-K, partial): the finite `x`-prefix stage `nfStageK x k T T' = λc e. x^{k+1} (c G T)` is a component of index `k` of `NG` (`nfStageK_NG`), and its `x`-depth under the binders `c e` is `k + 1` (`nfStageK_xdepth`). The criterion itself is not proved here: the `x`-depth is only unique for a head variable different from `x`. -/

#check @TLCA4.nfStageK
#check @TLCA4.nfStageK_NG
#check @TLCA4.nfStageK_xdepth
#check @TLCA4.nfStageK_zero
#check @TLCA4.nfStageK_index_of_convergent
#check @TLCA4.not_fixedPoint_of_MM_nfStageK_zero

/-! `Start/StarHeightK3Metabelian.lean` (big round 2, run 4, rebuilt in run 7; item S1, M28-STARHEIGHT-S3-CORE): the
count `K3 k = {w | b0count 0 w % 3 = k}` is **not recognized by any metabelian finite group**
(`PST.K3_not_recognized_metabelian`, `PST.K3_not_recognized_of_derivedSeries_two`): the double
commutator of the actions of `a`, `b`, `a`, `bb` on (state, count mod 3) is the shift by `2`
(`PST.k3_doubleCommutator`). A statement about recognizers, not about star height. -/

#check @GeneralizedStarHeight.PST.k3Perm_apply
#check @GeneralizedStarHeight.PST.k3_doubleCommutator
#check @GeneralizedStarHeight.PST.K3_not_recognized_metabelian
#check @GeneralizedStarHeight.PST.K3_not_recognized_of_derivedSeries_two

/-! `Start/StarHeightTwoS3.lean` (big round 2, run 4, rebuilt in run 7; M28-STARHEIGHT-TWO-S3): every language
recognized by `S₃` has generalized star height at most one (`A₃` is abelian of index `2`), hence at
most two. -/

#check @GeneralizedStarHeight.height_one_of_S3
#check @GeneralizedStarHeight.height_two_of_S3

/-! `Start/LambdaPiLFTEqIncomplete.lean` (M23-LF-TEQ-INCOMPLETE): **completeness fails for `TEq`**.
Its β-rule accepts a kind as the domain of the abstraction, so `TEq` derives
`Πz:((λx:∗. x) (Πy:X. X)). X ≡ Πz:(Πy:X. X). X : ∗` in `X : ∗`, which the algorithm rejects (the
domains have skeletons `base` and `base → base`); and the recorded first missing lemma
`TEq.validityE` is false (`Start/LambdaPiTypingE.lean`). -/

#check @LambdaPi.teq_not_complete
#check @LambdaPi.ti_redex_untyped
#check @LambdaPi.teq_validityE_false

/-! `Start/LambdaPiTypingE.lean`, `Start/LambdaPiLFLevel.lean` (M23-LF-EQUIV-COMPLETE): the
βη-typing `TypingE` of `λΠ` with weakening, substitution, inversion, validity, context
conversion and subject reduction for weak head reduction; the syntactic level (object, type,
kind) of raw terms, preserved by raw β, η and erasure of annotations; typable terms have levels;
hence the context-free erasure `er` is invariant under βη-conversion of typable types, with no
subject reduction for η. -/

#check @LambdaPi.TypingE.validity
#check @LambdaPi.TypingE.whRed
#check @LambdaPi.TypingE.lvl
#check @LambdaPi.Lvl.betaEtaConv
#check @LambdaPi.TypingE.er_object
#check @LambdaPi.TypingE.er_conv

/-! `Start/LambdaPiLFAlgE.lean`, `Start/LambdaPiLFComplete.lean`, `Start/LambdaPiLFSound.lean`,
`Start/LambdaPiLFDecide.lean` (M23-LF-EQUIV-COMPLETE, M23-LF-EQUIV): Harper and Pfenning's
type-directed algorithm indexed by the erasure, the corrected declarative equality `TEqE` and
its validity; **completeness** by the Kripke logical relation, **soundness**, **termination** on
typable terms, and **decidability** of the declarative equality of typable terms. -/

#check @LambdaPi.EqvE.symm
#check @LambdaPi.EqvE.trans
#check @LambdaPi.LRE.escape
#check @LambdaPi.TEqE.validity
#check @LambdaPi.TEqE.fundamental
#check @LambdaPi.TEqE.complete
#check @LambdaPi.AlgEqE.sound
#check @LambdaPi.TEqE.iff_algEq
#check @LambdaPi.algRun_correct
#check @LambdaPi.algRun_terminates
#check @LambdaPi.TEqE.decide_spec
#check @LambdaPi.decideTEqE_spec
#check @LambdaPi.TEqE.decidable

/-! `Start/MLTTSyntax.lean` … `Start/MLTTConsequences.lean` (M30-MLTT-DECL, M30-MLTT-LR,
M30-MLTT-FUND, M30-MLTT-NORM): Martin-Löf type theory with Π, a non-cumulative Russell hierarchy
`U l : U (l+1)`, ℕ with `natrec` and ⊥ with `emptyrec`, with βη judgemental equality.  A
Kripke logical relation over a generic equality (Abel, Öhman and Vezzosi), with universe levels
by well-founded recursion; the **fundamental theorem** for every judgement form; hence **weak head
normalization**, **injectivity of Π and of the universe hierarchy**, **canonicity** for ℕ and
**consistency**. -/

#check @MLTT.Der.ren
#check @MLTT.TRed.det
#check @MLTT.declEq
#check @MLTT.TyR.lift
#check @MLTT.TyR.good
#check @MLTT.TyR.wk
#check @MLTT.TyR.neutral
#check @MLTT.SubstR.ids
#check @MLTT.Der.valid
#check @MLTT.HasTy.whnf
#check @MLTT.WfTy.whnf
#check @MLTT.TyEq.pi_inj
#check @MLTT.TyEq.univ_inj
#check @MLTT.Neutral.not_closed
#check @MLTT.canonicity
#check @MLTT.consistency

/-! `Start/MLTTInversion.lean` … `Start/MLTTAlgComplete.lean` (M30-MLTT-INV, M30-MLTT-ALG): the
syntactic metatheory of MLTT derived from the fundamental theorem (substitution, context
conversion, inversion of typing, uniqueness of the types of neutral terms, heads of equal weak head
normal types); the type-directed conversion algorithm of Abel, Öhman and Vezzosi for the
hierarchy, compared at universes as types; its **soundness**, weakening, stability, conversion,
**symmetry**, **transitivity**, lifting of neutrals by η-expansion; the algorithmic generic
equality, and by the fundamental theorem at it, **completeness**: `DEq Γ t u A ↔ TmUp Γ t u A`
and `TyEq Γ A B ↔ TyUp Γ A B`. -/

#check @MLTT.Neutral.tyUnique
#check @MLTT.HasTy.ctxConv
#check @MLTT.Alg.sound
#check @MLTT.Alg.stab
#check @MLTT.Alg.symm
#check @MLTT.Alg.trans
#check @MLTT.TyR.liftNe
#check @MLTT.algEq
#check @MLTT.TyEq.iff_alg
#check @MLTT.DEq.iff_alg

/-! `Start/MLTTDecideRun.lean`, `Start/MLTTDecideCorrect.lean`, `Start/MLTTDecide.lean`
(M30-MLTT-CONV): the conversion algorithm as a program with fuel (untyped weak head normalization,
neutral comparison returning the reduced inferred type, short-circuits at products and at
`natrec`); its answers are correct on typed inputs, it answers for large fuel on terms with
algorithmic derivations; hence **judgemental equality of well-formed types and of typed terms of
MLTT is decidable**. -/

#check @MLTT.cRun_correct
#check @MLTT.Alg.terminates
#check @MLTT.TyEq.decide_spec
#check @MLTT.DEq.decide_spec
#check @MLTT.decideTyEq_spec
#check @MLTT.decideDEq_spec
#check @MLTT.TyEq.decidable
#check @MLTT.DEq.decidable

/-! `Start/MLTTCheck.lean`, `Start/MLTTCheckDecide.lean` (M30-MLTT-CHECK): a bidirectional type
checker for MLTT in the style of Agda's internal syntax (abstractions checked against products,
everything else inferred, conversion by the decision procedure); **sound** for every term,
**complete** on the bidirectional fragment (no abstraction at the head of an application),
**terminating**; hence `⊢ Γ`, `Γ ⊢ A` and `Γ ⊢ t : A` are decidable on the fragment. -/

#check @MLTT.WfTy.univ
#check @MLTT.tc_sound
#check @MLTT.Shape.ok
#check @MLTT.tc_terminates
#check @MLTT.HasTy.check_spec
#check @MLTT.HasTy.decidable
#check @MLTT.WfTy.decidable
#check @MLTT.WfCtx.decidable
#check @MLTT.typeCheck_decidable

/-! `Start/MLTTFullRed.lean`, `Start/MLTTNormalize.lean` (M30-MLTT-WN): full reduction of MLTT
(β and `natrec`, under binders and in types), subject reduction for it, anti-renaming, and the
normalizing generic equality `wnEq`; by the fundamental theorem at it, **every typable term and
every well-formed type of MLTT has a normal form**. -/

#check @MLTT.FStep.deq
#check @MLTT.FStep.unrename
#check @MLTT.wnEq
#check @MLTT.HasTy.wn
#check @MLTT.WfTy.wn

/-! `Start/MLTTPTS.lean` (M30-UNIFY-PTS-MLTT): the Π-and-universe fragment of MLTT as the absorbed
pure type system `mlttPTS` (sorts ℕ, axioms `l : l+1`, rules `(i, j, max i j)`): the erasure of
domain annotations is **sound** for typing (through the absorbed confluence), erasures of legal
terms are weakly normalizing, every legal term reduces to one with a normal erasure, and the
remaining statement `AnnotationWN` gives **strong normalization of `mlttPTS`** by the absorbed
`weak_implies_strong`. -/

#check @MLTT.mlttPTS
#check @MLTT.converts_tyEq
#check @MLTT.HasType.toTm
#check @MLTT.Legal.toTm_wn
#check @MLTT.Legal.reduces_nf
#check @MLTT.normal_of_nf
#check @MLTT.mlttPTS_sn_of_annotationWN
#check @MLTT.mlttPTS_consistent

/-! `Start/MLTTPTSNormal.lean` (M30-UNIFY-PTS-ANNOT): **`mlttPTS` is weakly, hence strongly,
normalizing**, with no hypothesis.  The proof does not erase annotations: a Tait predicate on the
annotated terms, whose reading of a product asks its members to have a normal form
(`Means`, `U`), closure of the members under expansion and the fact that every readable type
and every member has a normal form (`Means.cr`), and the fundamental lemma (`fundamental`).
`annotationWN` is the statement `Start/MLTTPTS.lean` left open. -/

#check @MLTT.PTSNormal.wn_of_rename
#check @MLTT.PTSNormal.Means.unique
#check @MLTT.PTSNormal.Means.cr
#check @MLTT.PTSNormal.fundamental
#check @MLTT.PTSNormal.mlttPTS_weaklyNormalizing
#check @MLTT.PTSNormal.mlttPTS_stronglyNormalizing
#check @MLTT.PTSNormal.annotationWN

/-! `Start/MLTTPTSCumulative.lean` (M34-PCC-ANCHOR-CUMULATIVE): the core rules of the `pcc` proof
checker, `mlttPTS` with a universe fitting every higher universe.  Without cumulativity the rules
are exactly `mlttPTS`; with it they derive more; a type that fits another has fewer members in
the reading of types of `Start/MLTTPTSNormal.lean`, and so **every term typed in the cumulative
hierarchy has a normal form**, for all universes at once. -/

#check @MLTT.Cumulative.pars_iff_reduces
#check @MLTT.Cumulative.typed_alike_iff
#check @MLTT.Cumulative.valid_alike_iff
#check @MLTT.Cumulative.HasType.cumulative
#check @MLTT.Cumulative.typed_sort_zero_two
#check @MLTT.Cumulative.not_hasType_sort_zero_two
#check @MLTT.Cumulative.fits_into
#check @MLTT.Cumulative.fundamental
#check @MLTT.Cumulative.typed_wn
#check @MLTT.Cumulative.cumulative_weaklyNormalizing

/-! ### M31: bridges between the parts of the library

`Start/BridgeComputability.lean`, `Start/BridgeMinsky.lean` (M31-BRIDGE-INSEPARABLE,
M31-BRIDGE-BLUM, M31-BRIDGE-MINSKY): λ-decidability is computability; recursive inseparability,
the Blum measure, the gap theorem, Levin search, counter machines and F<: over the λ-calculus. -/

#check @lambdaDecidable_iff_computablePred
#check @Lambda.Inseparable.no_lambda_separation
#check @Complexity.exists_lambda_not_withinFuel
#check @Complexity.exists_gap_lambda
#check @Complexity.levin_optimal_codes
#check @ComputablePred.of_lambdaDecidable_encode
#check @Minsky.Universal.cm_halts_not_lambdaDecidable
#check @FsubCode.sub_not_lambdaDecidable

/-! `Start/BridgeStlc.lean` (M31-BRIDGE-STLC): the simply typed λ-calculus interpreted in the
assemblies over any PCA, soundly for βη-conversion. -/

#check @Stlc.asmTm
#check @Stlc.asmTm_tracked
#check @Stlc.asmTm_conv
#check @Stlc.asmTm_nf

/-! `Start/BridgeLambdaEnv.lean`, `Start/BridgeCBPV.lean` (M31-BRIDGE-CBPV): the core's lifting and
single substitution as parallel substitutions; the source calculus of CBPV is the λ core, and its
call-by-name and call-by-value steps are β-steps of the core. -/

#check @Lambda.lift_eq_substEnv
#check @Lambda.subst_zero_eq_substEnv
#check @CBPV.STm.toLambda_beta
#check @CBPV.NStep.toLambda
#check @CBPV.VStep.toLambda

/-! `Start/BridgeSystemFC.lean` (M31-BRIDGE-SYSTEMFC): System FC with coercions is System FC with
data types at the empty data signature, with typing and reduction preserved. -/

#check @FCBridge.embTy_tyInst
#check @FCBridge.embTm_subst
#check @FCBridge.coTyping_emb
#check @FCBridge.typing_emb
#check @FCBridge.step_emb

/-! `Start/BridgeStarHeight.lean` (M31-BRIDGE-STARHEIGHT): a regular language over `Bool` has
generalized star height at most `3` and is decided in constant space by a host machine. -/

#check @Complexity.Space.DFASim.accepts_iff
#check @Complexity.Space.dspace_of_isRegular
#check @GeneralizedStarHeight.regular_starHeight_dspace

/-! `Start/BridgeWL.lean` (M31-BRIDGE-WL): a host multi-tape machine compiles step for step into a
WL machine, so the WL lower bound holds for host machines, and no host machine decides `k`-WL
equivalence within a polynomial of degree `a < c k / 2` in its input length. -/

#check @WLBridge.rel_run
#check @WLBridge.haltsIn_tm
#check @WLTime.multiTape_lower_bound
#check @WLTime.multiTape_not_poly

/-! `Start/BridgeGL.lean` (M31-BRIDGE-LOGIC): GL is sound for every classical provability system
(Löb's axiom from the abstract Löb theorem), complete for models of bounded size, and its
theoremhood is decided by a primitive recursive procedure, hence λ-decidable. -/

#check @Lambda.Lob.ProvabilitySystem.gl_sound
#check @ModalGL.Fml.ofNat_toNat
#check @ModalGL.complete_fin
#check @ModalGL.decideGL_iff
#check @ModalGL.decideGL_primrec
#check @ModalGL.provable_lambdaDecidable

/-! `Start/BridgeSkT.lean` (M31-BRIDGE-SKELETON): skeleton terms of `CC^ω` erase to simply typed
λ-terms, with β-steps simulated, so every skeleton term is strongly normalizing. -/

#check @PureTypeSystem.CCO.SkF.SkT.erase_beta
#check @PureTypeSystem.CCO.SkF.SkT.Step.erase
#check @PureTypeSystem.CCO.SkF.SkT.erase_typing
#check @PureTypeSystem.CCO.SkF.SkT.sn

/-! `Start/BridgeSizeChange.lean` (M31-BRIDGE-SIZECHANGE): a two-counter machine whose call graph
is size-change terminating halts on every input. -/

#check @FsubGhelli.CM.callGraph
#check @FsubGhelli.CM.descent
#check @FsubGhelli.CM.halts_of_sct
#check @FsubGhelli.CM.halts_of_criterion

/-! `Start/BridgeSolenoidal.lean` (M31-BRIDGE-SOLENOIDAL): solenoidal machines compile step for
step into one-tape host machines; the recorder reaches a terminal configuration iff the host
machine halts. -/

#check @Solenoidal.Machine.rel_run
#check @Solenoidal.Machine.halts_iff_host
#check @Solenoidal.Recorder.terminal_iff_host

/-! ### M31 phase 2: foundations

`Start/BridgeMLTTLambda.lean` (M31-FOUND-MLTT-LAMBDA): MLTT erases to the λ core; the erasure
commutes with substitution, simulates full reduction on the pure fragment, and the erasure of a
typable pure term has a β-normal form. -/

#check @MLTT.Tm.erase_subst
#check @MLTT.Tm.erase_inst
#check @MLTT.FStep.erase
#check @MLTT.NfB.erase_normal
#check @MLTT.HasTy.erase_hasNormalForm

/-! `Start/BridgeLambdaPCA.lean` (M31-FOUND-REALIZABILITY): the term model of the λ core is a total
combinatory algebra; over it and over Kleene's first algebra the morphisms of the natural-number
assemblies are exactly the computable functions. -/

#check @Realizability.TermModel.instTCA
#check @Realizability.TermModel.conv_common
#check @Realizability.TermModel.tracked_iff_computable
#check @Realizability.Kleene.tracked_iff_computable
#check @Realizability.tracked_termModel_iff_kleene

/-! `Start/BridgeCwAMLTT.lean` (M31-FOUND-CWA-MLTT): `λΠ` embeds into the pure type system of
MLTT and hence into MLTT; a derivable `λΠ` judgement is an MLTT judgement and is interpreted,
uniquely, in every category-with-attributes model with injective products. -/

#check @LambdaPi.Tm.toPTS_inst
#check @LambdaPi.Typing.toPTS
#check @LambdaPi.Typing.toMLTT
#check @LambdaPi.Typing.mltt_and_model

/-! `Start/RigidityFoundation.lean` (M26-UNIFY-RIGIDITY-FOUNDATION): relativised s-m-n; the host
jump and the upstream jump are Turing equivalent for every oracle, and so are their iterates;
upstream oracle programs and host indices translate both ways, uniformly in the oracle. -/

#check @Lambda.Oracle.exists_index_param
#check @Lambda.Oracle.dom_turingReducible_jumpChar
#check @Lambda.Oracle.jumpChar_reduces_jump
#check @Lambda.Oracle.jump_reduces_jumpChar
#check @Lambda.Oracle.hostIterate_equiv
#check @Lambda.Oracle.exists_index_of_code
#check @Lambda.Oracle.exists_code_of_index

/-! `Start/DepthThreeFoundation.lean` (M26-UNIFY-DEPTHTHREE, circuit half): every upstream
`Circuit3` is a `Σ₃` host circuit computing the same function, with at most `gateCount ^ 2` gates
(host circuits are trees). The polynomial-time machine half is M26-UNIFY-DEPTHTHREE-COBMT. -/

#check @Complexity.DepthThreeHost.fromCircuit3_eval
#check @Complexity.DepthThreeHost.fromCircuit3_isSigma3
#check @Complexity.DepthThreeHost.fromCircuit3_gates
#check @Complexity.DepthThreeHost.toCircuit3_fromCircuit3_eval

/-! `Start/CobRegProg.lean`, `Start/CobRegCost.lean` (M26-UNIFY-DEPTHTHREE-COBMT, first two
layers): Cobham terms compile to word-register programs, correctly and with polynomial cost. -/

#check @Complexity.CobMT.compile_spec
#check @Complexity.CobMT.compile_cost

/-! `Start/CobMultiTape.lean`, `Start/CobMultiTapeSim.lean`, `Start/CobMultiTapeMain.lean`
(M26-UNIFY-DEPTHTHREE-COBMT, M27-POLYTIME-MODEL-EQUIV): word-register programs run on
`FiniteMultiTapeMachine`s within their cost; with the converse
`MultiTapeCobham.inP_of_multiTapeHaltsIn`, Cobham's `P` is exactly polynomial time on multi-tape
machines. -/

#check @Complexity.CobMT.sim
#check @Complexity.CobMT.cobMachine_haltsIn
#check @Complexity.CobMT.multiTape_of_inP
#check @Complexity.CobMT.multiTape_decide_of_inP
#check @Complexity.CobMT.inP_iff_multiTape

/-! `Start/OracleElimSpace.lean`, `Start/OracleElimGadget.lean`, `Start/BgsTqbf.lean`
(M15-BGS-EQUAL): oracle Cobham terms compiled into plain tape programs with the query replaced by a
polynomial-space gadget; `TQBF` has one (its evaluator run on scratch registers), so
`NP^TQBF ⊆ PSPACE ⊆ P^TQBF`, i.e. `P^TQBF = NP^TQBF = PSPACE`. -/

#check @Complexity.Space.Elim.compileTOK
#check @Complexity.Space.Elim.gadgetOK_iter
#check @Complexity.Space.Elim.pspace_of_inNP_rel_gadget
#check @Complexity.Space.Elim.inP_rel_tqbf_of_pspace
#check @Complexity.bgs_equal_tqbf


/-! `Start/TqbfOracleSpace.lean` (`M15-BGS-EQUAL`, partial): the collapse `P^TQBF = NP^TQBF = PSPACE` of `Start/BgsTqbf.lean` recorded together with the oracle-space inclusion `PSPACE ⊆ PSPACE^TQBF` (`inPSPACE_rel_tqbf_of_inNP`, `bgs_equal_tqbf_rel`), and `Qbf.tqbfLang` in `PSPACE^TQBF`. The converse inclusion `PSPACE^TQBF ⊆ PSPACE` is still open. -/

#check @Complexity.Space.tqbfOracle
#check @Complexity.Space.tqbfLang_mem_odspace_tqbf
#check @Complexity.Space.inPSPACE_rel_tqbf_of_inNP
#check @Complexity.Space.bgs_equal_tqbf_rel
#check @Complexity.peqNP_rel_tqbf

/-! ### M33: absorbed from openai/math, second round (families 242 and 129), with bridges -/

#check @SingleFold.main
#check @Lambda.Diophantine.rePred_singleFold
#check @Lambda.Diophantine.rePred_diophantine
#check @Lambda.Diophantine.hasNormalForm_diophantine
#check (Lambda.Diophantine.hilbert_tenth : ∃ m, ∃ P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ,
    ¬ ComputablePred (Lambda.Diophantine.Solvable P) ∧ Lambda.Diophantine.SingleFoldAt P)
#check @OneWayLiveness.main_theorem
#check @TwoWayComplementation.complementation_lower_bound_finite
#check @TwoWayComplementation.explicit_family_main
#check @TwoWayComplementation.no_polynomial_determinization
#check @OneWayLiveness.owl_isRegular
#check @OneWayLiveness.owl_height_le_three
#check @OneWayLiveness.owl_regular_but_two_way_expensive
