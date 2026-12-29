import PolygonHomology

/-! A compact view of the public interfaces and their hypotheses. -/
open Polygon Polygon.Motion Polygon.Regions Polygon.Transfer

#print Polygon.Bar.H₁
#print Polygon.Motion.B
#print Polygon.Motion.ExchangeH₁
#print Polygon.Motion.Cut
#check Polygon.Motion.Cut.comparison
#check Polygon.Motion.comparison_natural

#print Polygon.Motion.Graph.HasOdd
#print Polygon.Motion.Graph.Circuit
#print Polygon.Motion.Graph.Path
#check Polygon.Motion.Graph.HasOdd.generation
#check Polygon.Motion.Model.theorem_4_2_2
#print Polygon.Regions.Pieces
#print Polygon.Regions.Pieces.model
#check Polygon.Regions.Pieces.main

#print Polygon.Motion.Model.GeometricInput
#print Polygon.Motion.Model.Chart
#check Polygon.Motion.Model.classify
#check Polygon.Motion.Model.criterion
#check Polygon.Motion.Problem.reduced_zero
#check Polygon.Motion.Problem.density_of_closure
#check Polygon.Motion.summable_obstruction

#check Polygon.Transfer.trH₁
#print Polygon.Detection.Cover
#check Polygon.Detection.Cover.five
#check Polygon.Detection.Cover.twelve
#check Polygon.Detection.line_family
#check Polygon.Band.cross_self_orbits
#check Polygon.Band.strip_iff
#check Polygon.Mirror.no_symmetric_filling
#check Polygon.Block.independent
#check Polygon.Block.local_cut
#check Polygon.Block.degree_and_diameter
#check Polygon.Growth.impossible
#print Polygon.Regions.RingOfSets
#print Polygon.Regions.RingOfSets.Simple
#check Polygon.Regions.RingOfSets.comparison
#check Polygon.Regions.RingOfSets.main
#check Polygon.Regions.readers
