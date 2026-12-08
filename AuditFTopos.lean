import MLEST.UniformTopos.FToposEndpoint

open MLEST.HUInfinity
open MLEST.UniformTopos

#eval "S1 Interpreted language and full stratified comprehension"
#check @FStratifiedReadout.HasStratifiedRank
#check @FStratifiedReadout.LabelReadout.window_stratified_rank_from_ground
#check @NumberedFWindow.interpreted_extensionality
#print axioms FStratifiedReadout.LabelReadout.window_stratified_rank_from_ground

#eval "S2 Exact all-sets object, universal set, and singleton"
#check @NumberedFWindow.all_sets_admitted
#check @NumberedFWindow.all_sets_is_power
#check @NumberedFWindow.universe_omitted
#check @NumberedFWindow.singleton_universe_admitted
#print axioms NumberedFWindow.singleton_universe_admitted

#eval "S3 Atomic naming and tagged pairs with exact local graphs and power incidence"
#check @NumberedFWindow.names1
#check @NumberedFWindow.names2
#check @NumberedFWindow.names3
#check @NumberedFWindow.names4
#check @NumberedFWindow.pair_atom
#check @NumberedFWindow.local_f_pr
#print axioms NumberedFWindow.local_f_pr

#eval "S4 All ambient represented maps and the ordinary ETCS axioms"
#check @NumberedFWindow.exact_graph_admitted
#check @FTaggedGraphs.admittedGraphEquiv
#check @FTaggedGraphs.taggedIdentity_edges
#check @FTaggedGraphs.taggedCompose_edges
#check @FTaggedGraphs.taggedCategory
#check @FFiniteLimits.OrdinaryETCS
#check @NumberedFWindow.ordinary_etcs
#check @FFiniteLimits.has_pullbacks
#print axioms NumberedFWindow.ordinary_etcs

#eval "S5 One numbered history with an admitted hereditary-uniform NNO"
#check @LargeSeed.movingHistoryLabel_historyAt
#check @ER.CountableDiagram.numbered_window_history
#check @ER.CountableDiagram.named_hu_nno_admitted
#print axioms ER.CountableDiagram.named_hu_nno_admitted

#eval "S6 Strict HU size comparison and the categorical Cantor bound"
#check @ER.CountableDiagram.hu_injects_into_all_sets
#check @ER.CountableDiagram.all_sets_no_injection_to_hu_in_reduct
#check @FRankNames.cutoff_strict_power_categorical
#check @FRankNames.cutoff_no_domain_set
#print axioms ER.CountableDiagram.hu_injects_into_all_sets
#print axioms ER.CountableDiagram.all_sets_no_injection_to_hu_in_reduct

#eval "S7 Common carrier and explicit Erdős–Rado hypothesis"
#print HasNumberedLargeWindow
#check (f_topos_two_level_from_ER : ER.ERPartitionTheorem → HasNumberedLargeWindow)
#print axioms f_topos_two_level_from_ER
