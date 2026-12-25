import KempeClawFree
import KempeClawFreeProofs
import KempeComplexity

-- KempeComplexity/Theorem.lean
#print axioms KempeComplexity.mainStatement

-- KempeClawFree/AddedColours.lean
#print axioms KempeClawFree.AddedColours.Adding.starAdded
#print axioms KempeClawFree.AddedColours.Adding.starColour
#print axioms KempeClawFree.AddedColours.Adding.triAdded
#print axioms KempeClawFree.AddedColours.Adding.triColour
#print axioms KempeClawFree.AddedColours.Adding.IsAdded
#print axioms KempeClawFree.AddedColours.Adding.addedColour
#print axioms KempeClawFree.AddedColours.Adding.negatorSeriesCount

-- KempeClawFree/CanonicalColourings.lean
#print axioms KempeClawFree.CanonicalColourings.Protected.Three.orRow
#print axioms KempeClawFree.CanonicalColourings.Protected.Three.orRing
#print axioms KempeClawFree.CanonicalColourings.Protected.Three.orComp
#print axioms KempeClawFree.CanonicalColourings.Protected.Three.andComp
#print axioms KempeClawFree.CanonicalColourings.Protected.Three.sigmaOr
#print axioms KempeClawFree.CanonicalColourings.Protected.Three.sigmaAnd
#print axioms KempeClawFree.CanonicalColourings.Protected.Three.sigma
#print axioms KempeClawFree.CanonicalColourings.Protected.Three.triComp
#print axioms KempeClawFree.CanonicalColourings.Protected.Three.kappaFirst
#print axioms KempeClawFree.CanonicalColourings.Protected.Three.kappaEqual
#print axioms KempeClawFree.CanonicalColourings.Protected.Three.kappaSecond
#print axioms KempeClawFree.CanonicalColourings.Protected.Three.wireComp
#print axioms KempeClawFree.CanonicalColourings.Protected.Three.netComp
#print axioms KempeClawFree.CanonicalColourings.Protected.Three.canonical
#print axioms KempeClawFree.CanonicalColourings.Protected.DirectPaths.Transition
#print axioms KempeClawFree.CanonicalColourings.Protected.DirectPaths.Transition.tail
#print axioms KempeClawFree.CanonicalColourings.Protected.DirectPaths.Transition.route

-- KempeClawFree/ClawFree.lean
#print axioms KempeClawFree.ClawFree.IsClawFree

-- KempeClawFree/CubicNegators.lean
#print axioms KempeClawFree.CubicNegators.Three.w3Cls
#print axioms KempeClawFree.CubicNegators.Three.w3Colouring
#print axioms KempeClawFree.CubicNegators.Three.rhoIso

-- KempeClawFree/DigonSeries.lean
#print axioms KempeClawFree.DigonSeries.Adding.SeriesExpansion
#print axioms KempeClawFree.DigonSeries.Adding.SeriesWitness

-- KempeClawFree/EdgeKempeChanges.lean
#print axioms KempeClawFree.EdgeKempeChanges.EdgeColouring
#print axioms KempeClawFree.EdgeKempeChanges.IsEdgeKempeChain
#print axioms KempeClawFree.EdgeKempeChanges.IsEdgeKempeChange
#print axioms KempeClawFree.EdgeKempeChanges.EdgeKempeEquivalent

-- KempeClawFree/InvertingComponent.lean
#print axioms KempeClawFree.InvertingComponent.H

-- KempeClawFree/KempeChanges.lean
#print axioms KempeClawFree.KempeChanges.IsKempeChain
#print axioms KempeClawFree.KempeChanges.IsKempeChange
#print axioms KempeClawFree.KempeChanges.KempeEquivalent

-- KempeClawFree/MultipoleKempe.lean
#print axioms KempeClawFree.MultipoleKempe.Kempe.IsChain
#print axioms KempeClawFree.MultipoleKempe.Kempe.IsMove
#print axioms KempeClawFree.MultipoleKempe.Kempe.MoveEquiv

-- KempeClawFree/MultipoleOperations.lean
#print axioms KempeClawFree.MultipoleOperations.Multipole.Embedding.restrict
#print axioms KempeClawFree.MultipoleOperations.Glue.Pairing
#print axioms KempeClawFree.MultipoleOperations.Glue.Pairing.restrict
#print axioms KempeClawFree.MultipoleOperations.Glue.glue

-- KempeClawFree/Multipoles.lean
#print axioms KempeClawFree.Multipoles.Multipole
#print axioms KempeClawFree.Multipoles.Multipole.IsDangling
#print axioms KempeClawFree.Multipoles.Multipole.IsOfDegree
#print axioms KempeClawFree.Multipoles.Multipole.IsColouring

-- KempeClawFree/Negators.lean
#print axioms KempeClawFree.Negators.Negator.negator

-- KempeClawFree/ProtectedGates.lean
#print axioms KempeClawFree.ProtectedGates.Gates.orGate
#print axioms KempeClawFree.ProtectedGates.Protected.Gates.andGate
#print axioms KempeClawFree.ProtectedGates.Protected.Gates.orCoord
#print axioms KempeClawFree.ProtectedGates.Protected.Gates.gate
#print axioms KempeClawFree.ProtectedGates.Protected.Gates.slot

-- KempeClawFree/ProtectedNetworks.lean
#print axioms KempeClawFree.ProtectedNetworks.Protected.Network.Input.wireLength
#print axioms KempeClawFree.ProtectedNetworks.Protected.Network.Input.netPairs
#print axioms KempeClawFree.ProtectedNetworks.Protected.Network.Input.network

-- KempeClawFree/ProtectedSource.lean
#print axioms KempeClawFree.ProtectedSource.Graph
#print axioms KempeClawFree.ProtectedSource.Graph.IsLegal
#print axioms KempeClawFree.ProtectedSource.Graph.LegalConfiguration
#print axioms KempeClawFree.ProtectedSource.Graph.IsLegalReversal
#print axioms KempeClawFree.ProtectedSource.Graph.Reachable
#print axioms KempeClawFree.ProtectedSource.Graph.Protected

-- KempeClawFree/RegularBlocks.lean
#print axioms KempeClawFree.RegularBlocks.Blocks.blocks

-- KempeClawFreeProofs/Adding/DigonCover.lean
#print axioms KempeClawFreeProofs.Adding.DigonCover.moveEquiv_lift

-- KempeClawFreeProofs/Adding/SeriesChains.lean
#print axioms KempeClawFreeProofs.Adding.SeriesWitness.isChain_liftChain

-- KempeClawFreeProofs/Adding/SeriesClassification.lean
#print axioms KempeClawFreeProofs.Adding.SeriesWitness.chain_classification

-- KempeClawFreeProofs/Adding/SeriesNegatorWitness.lean
#print axioms KempeClawFreeProofs.Adding.negatorSeriesWitness

-- KempeClawFreeProofs/Adding/SeriesPhysicalCounts.lean
#print axioms KempeClawFreeProofs.Protected.Adding.seriesCount_eq_physical_sum
#print axioms KempeClawFreeProofs.Protected.Adding.sum_seriesCount

-- KempeClawFreeProofs/Blocks.lean
#print axioms KempeClawFreeProofs.Blocks.card_neighborSet
#print axioms KempeClawFreeProofs.Blocks.connected
#print axioms KempeClawFreeProofs.Blocks.outerEdge_injective
#print axioms KempeClawFreeProofs.Blocks.isColouring_readG
#print axioms KempeClawFreeProofs.Blocks.lift
#print axioms KempeClawFreeProofs.Blocks.readG_lift

-- KempeClawFreeProofs/BlocksMoves.lean
#print axioms KempeClawFreeProofs.BlocksMoves.edgeKempeEquivalent_lift

-- KempeClawFreeProofs/BlocksProjection.lean
#print axioms KempeClawFreeProofs.BlocksProjection.difference_eq_link_preimage
#print axioms KempeClawFreeProofs.BlocksProjection.readG_swap_chain

-- KempeClawFreeProofs/Closure.lean
#print axioms KempeClawFreeProofs.Closure.iota_zero_emap_eq_iota_one_emap_iff
#print axioms KempeClawFreeProofs.Closure.exists_iota_emap_eq
#print axioms KempeClawFreeProofs.Closure.isOfDegree_double
#print axioms KempeClawFreeProofs.Closure.not_isDangling_double
#print axioms KempeClawFreeProofs.Closure.connected_double
#print axioms KempeClawFreeProofs.Closure.pr_diag
#print axioms KempeClawFreeProofs.Closure.isColouring_diag
#print axioms KempeClawFreeProofs.Closure.isColouring_pr
#print axioms KempeClawFreeProofs.Closure.pRelated_pr

-- KempeClawFreeProofs/ClosureMoves.lean
#print axioms KempeClawFreeProofs.ClosureMoves.moveEquiv_diag

-- KempeClawFreeProofs/ClosureProjection.lean
#print axioms KempeClawFreeProofs.Closure.restrict_chain_union

-- KempeClawFreeProofs/CoreContracts.lean
#print axioms KempeClawFreeProofs.CoreContracts.NetworkProjection.every_order_prefix_legal
#print axioms KempeClawFreeProofs.CoreContracts.NetworkProjection.pair_related_reflection

-- KempeClawFreeProofs/Inverting.lean
#print axioms KempeClawFreeProofs.Inverting.law

-- KempeClawFreeProofs/Kempe.lean
#print axioms KempeClawFreeProofs.Kempe.IsClosed.chain_subset
#print axioms KempeClawFreeProofs.Kempe.isClosed_of_forall
#print axioms KempeClawFreeProofs.Kempe.moveEquiv_swapOn
#print axioms KempeClawFreeProofs.Kempe.edgeKempeEquivalent_of_isClosed

-- KempeClawFreeProofs/LineGraph.lean
#print axioms KempeClawFreeProofs.LineGraph.chain_transfer
#print axioms KempeClawFreeProofs.LineGraph.change_transfer
#print axioms KempeClawFreeProofs.LineGraph.transfer
#print axioms KempeClawFreeProofs.LineGraph.clawFree
#print axioms KempeClawFreeProofs.LineGraph.regular
#print axioms KempeClawFreeProofs.LineGraph.connected

-- KempeClawFreeProofs/Negator.lean
#print axioms KempeClawFreeProofs.Negator.card_vertex
#print axioms KempeClawFreeProofs.Negator.card_dangling
#print axioms KempeClawFreeProofs.Negator.isOfDegree
#print axioms KempeClawFreeProofs.Negator.law_a
#print axioms KempeClawFreeProofs.Negator.law_b

-- KempeClawFreeProofs/Parity.lean
#print axioms KempeClawFreeProofs.Parity.parity

-- KempeClawFreeProofs/Protected/Adding.lean
#print axioms KempeClawFreeProofs.Protected.Adding.cover
#print axioms KempeClawFreeProofs.Protected.Adding.hat
#print axioms KempeClawFreeProofs.Protected.Adding.hat_isColouring
#print axioms KempeClawFreeProofs.Protected.Adding.project_hat
#print axioms KempeClawFreeProofs.Protected.Adding.lift_reachable

-- KempeClawFreeProofs/Protected/AddingInterface.lean
#print axioms KempeClawFreeProofs.Protected.AddingInterface.network_added_incidence
#print axioms KempeClawFreeProofs.Protected.AddingInterface.network_slots_retained
#print axioms KempeClawFreeProofs.Protected.AddingInterface.network_interfaces_retained
#print axioms KempeClawFreeProofs.Protected.AddingInterface.network_triangles_retained

-- KempeClawFreeProofs/Protected/AddingSeries.lean
#print axioms KempeClawFreeProofs.Protected.Adding.seriesWitness
#print axioms KempeClawFreeProofs.Protected.Adding.hat_eq_seriesLift
#print axioms KempeClawFreeProofs.Protected.Adding.isChain_liftChain
#print axioms KempeClawFreeProofs.Protected.Adding.chain_classification_physical

-- KempeClawFreeProofs/Protected/Canonical.lean
#print axioms KempeClawFreeProofs.Protected.Three.netComp_agree
#print axioms KempeClawFreeProofs.Protected.Three.canonical_isColouring
#print axioms KempeClawFreeProofs.Protected.Three.project_canonical

-- KempeClawFreeProofs/Protected/ChainTools.lean
#print axioms KempeClawFreeProofs.Protected.ChainTools.difference_closed
#print axioms KempeClawFreeProofs.Protected.ChainTools.difference_swap
#print axioms KempeClawFreeProofs.Protected.ChainTools.isMove_of_connected_difference

-- KempeClawFreeProofs/Protected/ClosureInterface.lean
#print axioms KempeClawFreeProofs.Protected.ClosureInterface.read_path
#print axioms KempeClawFreeProofs.Protected.ClosureInterface.Simulation.reachable_iff
#print axioms KempeClawFreeProofs.Protected.ClosureInterface.graph_order

-- KempeClawFreeProofs/Protected/DirectPaths.lean
#print axioms KempeClawFreeProofs.Protected.DirectPaths.checked
#print axioms KempeClawFreeProofs.Protected.DirectPaths.gate_chain
#print axioms KempeClawFreeProofs.Protected.DirectPaths.gate_related
#print axioms KempeClawFreeProofs.Protected.DirectPaths.gate_slots
#print axioms KempeClawFreeProofs.Protected.DirectPaths.exhaustive
#print axioms KempeClawFreeProofs.Protected.DirectPaths.gateRoute_of_transition

-- KempeClawFreeProofs/Protected/Final.lean
#print axioms KempeClawFreeProofs.Protected.Final.reachable_iff
#print axioms KempeClawFreeProofs.Protected.Final.connected
#print axioms KempeClawFreeProofs.Protected.Final.degree
#print axioms KempeClawFreeProofs.Protected.Final.order_bound
#print axioms KempeClawFreeProofs.Protected.Final.protected_reduction

-- KempeClawFreeProofs/Protected/GateColouring.lean
#print axioms KempeClawFreeProofs.Protected.Three.sigma_isColouring
#print axioms KempeClawFreeProofs.Protected.Three.sigma_slot

-- KempeClawFreeProofs/Protected/GateLaws.lean
#print axioms KempeClawFreeProofs.Protected.Gates.gateState_isLegal

-- KempeClawFreeProofs/Protected/GateResidual.lean
#print axioms KempeClawFreeProofs.Protected.Three.sigmaAnd_residual_zero
#print axioms KempeClawFreeProofs.Protected.Three.sigmaAnd_residual_one

-- KempeClawFreeProofs/Protected/Network.lean
#print axioms KempeClawFreeProofs.Protected.Network.Input.isDangling_gateDanglingEdge
#print axioms KempeClawFreeProofs.Protected.Network.Input.network_connected
#print axioms KempeClawFreeProofs.Protected.Network.Input.card_vertex_mul_two_le
#print axioms KempeClawFreeProofs.Protected.Network.Input.card_vertex_le

-- KempeClawFreeProofs/Protected/PaperReduction.lean
#print axioms KempeClawFreeProofs.Protected.PaperReduction.reachable_iff
#print axioms KempeClawFreeProofs.Protected.PaperReduction.line_connected
#print axioms KempeClawFreeProofs.Protected.PaperReduction.line_clawFree
#print axioms KempeClawFreeProofs.Protected.PaperReduction.line_degree
#print axioms KempeClawFreeProofs.Protected.PaperReduction.line_reachable_iff
#print axioms KempeClawFreeProofs.Protected.PaperReduction.edgeKempeReduction
#print axioms KempeClawFreeProofs.Protected.PaperReduction.lineGraphReduction

-- KempeClawFreeProofs/Protected/Projection.lean
#print axioms KempeClawFreeProofs.Protected.Projection.card_piSet
#print axioms KempeClawFreeProofs.Protected.Projection.piSet_ne
#print axioms KempeClawFreeProofs.Protected.Projection.exists_pendantEdge_colour_iff
#print axioms KempeClawFreeProofs.Protected.Projection.piSet_eq_of_ne
#print axioms KempeClawFreeProofs.Protected.Projection.isLegalState_gateState
#print axioms KempeClawFreeProofs.Protected.Projection.slotBit_ne
#print axioms KempeClawFreeProofs.Protected.Projection.localState_project_eq
#print axioms KempeClawFreeProofs.Protected.Projection.project_isLegal
#print axioms KempeClawFreeProofs.Protected.Projection.slotBit_change_unique
#print axioms KempeClawFreeProofs.Protected.Projection.reachable_project_chain

-- KempeClawFreeProofs/Protected/ReachOrder.lean
#print axioms KempeClawFreeProofs.Protected.Source.Graph.mixedConfiguration_prefix_step
#print axioms KempeClawFreeProofs.Protected.Source.Graph.mixedConfiguration_list_eq

-- KempeClawFreeProofs/Protected/Simulation.lean
#print axioms KempeClawFreeProofs.Protected.Simulation.simulation_step
#print axioms KempeClawFreeProofs.Protected.Simulation.simulation_reachable

-- KempeClawFreeProofs/Protected/Source/OR2009/Certificates.lean
#print axioms KempeClawFreeProofs.Protected.Source.OR2009.complete_legal
#print axioms KempeClawFreeProofs.Protected.Source.OR2009.restrict_legal
#print axioms KempeClawFreeProofs.Protected.Source.OR2009.complete_step

-- KempeClawFreeProofs/Protected/Source/OR2009/Normalization.lean
#print axioms KempeClawFreeProofs.Protected.Source.OR2009.normalize

-- KempeClawFreeProofs/Protected/Source/OR2009/Reach.lean
#print axioms KempeClawFreeProofs.Protected.Source.OR2009.choices_reachable
#print axioms KempeClawFreeProofs.Protected.Source.OR2009.forward_with
#print axioms KempeClawFreeProofs.Protected.Source.OR2009.backward
#print axioms KempeClawFreeProofs.Protected.Source.OR2009.reachable_iff_with

-- KempeClawFreeProofs/Protected/Source/QCore.lean
#print axioms KempeClawFreeProofs.Protected.Source.Tait.q_core

-- KempeClawFreeProofs/Protected/Source/Tait.lean
#print axioms KempeClawFreeProofs.Protected.Source.Tait.preprocess

-- KempeClawFreeProofs/Protected/Source/TaitPairing.lean
#print axioms KempeClawFreeProofs.Protected.Source.Tait.free_parity

-- KempeClawFreeProofs/Three/W3.lean
#print axioms KempeClawFreeProofs.Three.w3Colouring_isColouring
#print axioms KempeClawFreeProofs.Three.eq_w3Colouring
#print axioms KempeClawFreeProofs.Three.swap_secondPath
#print axioms KempeClawFreeProofs.Three.rhoEdge_residual

-- KempeClawFreeProofs/Three/W3Topology.lean
#print axioms KempeClawFreeProofs.Three.dangling_chain_classification

-- KempeClawFreeProofs/Three/W3TopologyBase.lean
#print axioms KempeClawFreeProofs.Three.pathRule_iff
#print axioms KempeClawFreeProofs.Three.firstPath_physical
#print axioms KempeClawFreeProofs.Three.secondPath_physical

-- KempeClawFreeProofs/Three/W3TopologyEndpoints.lean
#print axioms KempeClawFreeProofs.Three.missing_not_pair_equal_colour

-- KempeClawFreeProofs/Three/W3TopologyExports.lean
#print axioms KempeClawFreeProofs.Three.both_paths_of_colouring
#print axioms KempeClawFreeProofs.Three.dangling_chain_path

-- KempeComplexity/Defs.lean
#print axioms KempeComplexity.KempeReachability
#print axioms KempeComplexity.VertexInstance

-- KempeComplexity/PSPACE.lean
#print axioms KempeComplexity.kempeReachability_mem_PSPACE
