import PolygonHomology
import Lean.Util.CollectAxioms

/-! Examine the transitive axiom dependencies of every safe declaration in the
project modules with the same collector as Lean's #print axioms. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut modules : Array Name := #[]
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`PolygonHomology).isPrefixOf mod then
      modules := modules.push mod
      for c in data.constants do
        if !c.isUnsafe then names := names.push c.name
  if names.isEmpty then throwError "No project declarations found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  let ok := [`propext, `Classical.choice, `Quot.sound]
  for a in s.axioms do
    unless ok.contains a do throwError "Unexpected axiom {a}"
  logInfo m!"Checked {names.size} safe declarations (including generated ones) across {modules.size} modules including root."
  logInfo m!"Transitive axiom set: {s.axioms.qsort Name.lt |>.toList}"

#print axioms Polygon.Bar.complex
#print axioms Polygon.Motion.Cut.kernel_J
#print axioms Polygon.Motion.Cut.comparison
#print axioms Polygon.Regions.Family.hOne
#print axioms Polygon.Regions.Family.cycle_iff
#print axioms Polygon.Regions.modTwo
#print axioms Polygon.Motion.Problem.Repair.classification
#print axioms Polygon.Motion.Integer.OddWitness.integral_iff
#print axioms Polygon.Motion.balanced_iff
#print axioms Polygon.Motion.formal_iff
#print axioms Polygon.Stable.Rules.stable_iff
#print axioms Polygon.Motion.Model.chart_step
#print axioms Polygon.Motion.Model.criterion
#print axioms Polygon.Motion.Model.classify
#print axioms Polygon.Transfer.trH₁
#print axioms Polygon.Transfer.push_tr_closed
#print axioms Polygon.Transfer.natural
#print axioms Polygon.Motion.comparison_natural
#print axioms Polygon.Motion.change_zero
#print axioms Polygon.Motion.summable_obstruction
#print axioms Polygon.Motion.Problem.reduced_zero
#print axioms Polygon.Motion.Problem.density_of_closure
#print axioms Polygon.Mirror.pentagon
#print axioms Polygon.Mirror.dodecagon
#print axioms Polygon.Mirror.no_symmetric_filling
#print axioms Polygon.Band.two_endpoints
#print axioms Polygon.Band.strip_iff
#print axioms Polygon.Band.quadratic_cancel
#print axioms Polygon.Block.finite_check
#print axioms Polygon.Block.independent
#print axioms Polygon.Block.local_cut
#print axioms Polygon.Block.degree_and_diameter
#print axioms Polygon.Growth.impossible
#print axioms Polygon.Motion.Graph.Circuit.injective
#print axioms Polygon.Motion.Graph.Circuit.link
#print axioms Polygon.Motion.Graph.Good.join
#print axioms Polygon.Motion.Graph.HasOdd.absorb
#print axioms Polygon.Motion.Graph.HasOdd.generation
#print axioms Polygon.Motion.Graph.HasOdd.formal_criterion
#print axioms Polygon.Motion.Stock.stable_table
#print axioms Polygon.Motion.Model.theorem_4_2_2
#print axioms Polygon.Motion.Model.stable_delta
#print axioms Polygon.Regions.Pieces.main
#print axioms Polygon.Examples.three_generation
#print axioms Polygon.Examples.two_nonzero
#print axioms Polygon.Detection.Cover.kernelIso
#print axioms Polygon.Detection.Cover.five
#print axioms Polygon.Detection.Cover.twelve
#print axioms Polygon.Detection.line_family
#print axioms Polygon.Regions.RingOfSets.pieces
#print axioms Polygon.Regions.RingOfSets.comparison
#print axioms Polygon.Regions.RingOfSets.main
#print axioms Polygon.Regions.readers
