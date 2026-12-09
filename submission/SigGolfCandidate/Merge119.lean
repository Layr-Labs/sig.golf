import SigGolfCandidate.Merge112
import SigGolfCandidate.Merge113
import SigGolfCandidate.Merge114
import SigGolfCandidate.Merge115
import SigGolfCandidate.Merge116
import SigGolfCandidate.Merge117
import SigGolfCandidate.Merge118
set_option linter.all false

section
namespace SigGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem tripleEnt_13_part_0 : (List.range' 0 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_5 : (List.range' 5 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_10 : (List.range' 10 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_15 : (List.range' 15 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_20 : (List.range' 20 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_25 : (List.range' 25 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_30 : (List.range' 30 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_35 : (List.range' 35 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_40 : (List.range' 40 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_45 : (List.range' 45 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_50 : (List.range' 50 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_55 : (List.range' 55 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_60 : (List.range' 60 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_65 : (List.range' 65 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_70 : (List.range' 70 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_75 : (List.range' 75 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_80 : (List.range' 80 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_85 : (List.range' 85 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_90 : (List.range' 90 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_95 : (List.range' 95 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_100 : (List.range' 100 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_105 : (List.range' 105 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_110 : (List.range' 110 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_115 : (List.range' 115 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13_part_120 : (List.range' 120 5).all (fun k => entCheck 13 k && s8Check 13 k) = true := by decide +kernel
private theorem tripleEnt_13 : (List.range' 0 125).all (fun k => entCheck 13 k && s8Check 13 k) = true := by
  exact (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 0 5 120 tripleEnt_13_part_0 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 5 5 115 tripleEnt_13_part_5 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 10 5 110 tripleEnt_13_part_10 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 15 5 105 tripleEnt_13_part_15 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 20 5 100 tripleEnt_13_part_20 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 25 5 95 tripleEnt_13_part_25 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 30 5 90 tripleEnt_13_part_30 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 35 5 85 tripleEnt_13_part_35 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 40 5 80 tripleEnt_13_part_40 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 45 5 75 tripleEnt_13_part_45 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 50 5 70 tripleEnt_13_part_50 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 55 5 65 tripleEnt_13_part_55 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 60 5 60 tripleEnt_13_part_60 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 65 5 55 tripleEnt_13_part_65 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 70 5 50 tripleEnt_13_part_70 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 75 5 45 tripleEnt_13_part_75 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 80 5 40 tripleEnt_13_part_80 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 85 5 35 tripleEnt_13_part_85 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 90 5 30 tripleEnt_13_part_90 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 95 5 25 tripleEnt_13_part_95 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 100 5 20 tripleEnt_13_part_100 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 105 5 15 tripleEnt_13_part_105 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 110 5 10 tripleEnt_13_part_110 (@check_range_add (fun k => entCheck 13 k && s8Check 13 k) 115 5 5 tripleEnt_13_part_115 tripleEnt_13_part_120))))))))))))))))))))))))
private theorem tripleBlock_13_part_0 : (List.range' 0 4).all (liveBlock 13) = true := by decide +kernel
private theorem tripleBlock_13_part_4 : (List.range' 4 4).all (liveBlock 13) = true := by decide +kernel
private theorem tripleBlock_13_part_8 : (List.range' 8 4).all (liveBlock 13) = true := by decide +kernel
private theorem tripleBlock_13_part_12 : (List.range' 12 4).all (liveBlock 13) = true := by decide +kernel
private theorem tripleBlock_13_part_16 : (List.range' 16 4).all (liveBlock 13) = true := by decide +kernel
private theorem tripleBlock_13_part_20 : (List.range' 20 4).all (liveBlock 13) = true := by decide +kernel
private theorem tripleBlock_13_part_24 : (List.range' 24 1).all (liveBlock 13) = true := by decide +kernel
private theorem tripleBlock_13 : (List.range' 0 25).all (liveBlock 13) = true := by
  exact (@check_range_add (liveBlock 13) 0 4 21 tripleBlock_13_part_0 (@check_range_add (liveBlock 13) 4 4 17 tripleBlock_13_part_4 (@check_range_add (liveBlock 13) 8 4 13 tripleBlock_13_part_8 (@check_range_add (liveBlock 13) 12 4 9 tripleBlock_13_part_12 (@check_range_add (liveBlock 13) 16 4 5 tripleBlock_13_part_16 (@check_range_add (liveBlock 13) 20 4 1 tripleBlock_13_part_20 tripleBlock_13_part_24))))))
theorem tripleCheck_13 : tripleCheck 13=true := by
  exact @tripleCheck_join 13 tripleEnt_13 tripleBlock_13
end SigGolfCandidate.T3M.Nonbinary
end

section
namespace SigGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem tripleEnt_14_part_0 : (List.range' 0 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_5 : (List.range' 5 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_10 : (List.range' 10 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_15 : (List.range' 15 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_20 : (List.range' 20 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_25 : (List.range' 25 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_30 : (List.range' 30 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_35 : (List.range' 35 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_40 : (List.range' 40 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_45 : (List.range' 45 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_50 : (List.range' 50 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_55 : (List.range' 55 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_60 : (List.range' 60 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_65 : (List.range' 65 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_70 : (List.range' 70 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_75 : (List.range' 75 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_80 : (List.range' 80 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_85 : (List.range' 85 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_90 : (List.range' 90 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_95 : (List.range' 95 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_100 : (List.range' 100 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_105 : (List.range' 105 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_110 : (List.range' 110 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_115 : (List.range' 115 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14_part_120 : (List.range' 120 5).all (fun k => entCheck 14 k && s8Check 14 k) = true := by decide +kernel
private theorem tripleEnt_14 : (List.range' 0 125).all (fun k => entCheck 14 k && s8Check 14 k) = true := by
  exact (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 0 5 120 tripleEnt_14_part_0 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 5 5 115 tripleEnt_14_part_5 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 10 5 110 tripleEnt_14_part_10 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 15 5 105 tripleEnt_14_part_15 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 20 5 100 tripleEnt_14_part_20 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 25 5 95 tripleEnt_14_part_25 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 30 5 90 tripleEnt_14_part_30 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 35 5 85 tripleEnt_14_part_35 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 40 5 80 tripleEnt_14_part_40 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 45 5 75 tripleEnt_14_part_45 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 50 5 70 tripleEnt_14_part_50 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 55 5 65 tripleEnt_14_part_55 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 60 5 60 tripleEnt_14_part_60 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 65 5 55 tripleEnt_14_part_65 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 70 5 50 tripleEnt_14_part_70 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 75 5 45 tripleEnt_14_part_75 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 80 5 40 tripleEnt_14_part_80 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 85 5 35 tripleEnt_14_part_85 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 90 5 30 tripleEnt_14_part_90 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 95 5 25 tripleEnt_14_part_95 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 100 5 20 tripleEnt_14_part_100 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 105 5 15 tripleEnt_14_part_105 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 110 5 10 tripleEnt_14_part_110 (@check_range_add (fun k => entCheck 14 k && s8Check 14 k) 115 5 5 tripleEnt_14_part_115 tripleEnt_14_part_120))))))))))))))))))))))))
private theorem tripleBlock_14_part_0 : (List.range' 0 4).all (liveBlock 14) = true := by decide +kernel
private theorem tripleBlock_14_part_4 : (List.range' 4 4).all (liveBlock 14) = true := by decide +kernel
private theorem tripleBlock_14_part_8 : (List.range' 8 4).all (liveBlock 14) = true := by decide +kernel
private theorem tripleBlock_14_part_12 : (List.range' 12 4).all (liveBlock 14) = true := by decide +kernel
private theorem tripleBlock_14_part_16 : (List.range' 16 4).all (liveBlock 14) = true := by decide +kernel
private theorem tripleBlock_14_part_20 : (List.range' 20 4).all (liveBlock 14) = true := by decide +kernel
private theorem tripleBlock_14_part_24 : (List.range' 24 1).all (liveBlock 14) = true := by decide +kernel
private theorem tripleBlock_14 : (List.range' 0 25).all (liveBlock 14) = true := by
  exact (@check_range_add (liveBlock 14) 0 4 21 tripleBlock_14_part_0 (@check_range_add (liveBlock 14) 4 4 17 tripleBlock_14_part_4 (@check_range_add (liveBlock 14) 8 4 13 tripleBlock_14_part_8 (@check_range_add (liveBlock 14) 12 4 9 tripleBlock_14_part_12 (@check_range_add (liveBlock 14) 16 4 5 tripleBlock_14_part_16 (@check_range_add (liveBlock 14) 20 4 1 tripleBlock_14_part_20 tripleBlock_14_part_24))))))
theorem tripleCheck_14 : tripleCheck 14=true := by
  exact @tripleCheck_join 14 tripleEnt_14 tripleBlock_14
end SigGolfCandidate.T3M.Nonbinary
end

section
namespace SigGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem tripleEnt_15_part_0 : (List.range' 0 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_5 : (List.range' 5 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_10 : (List.range' 10 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_15 : (List.range' 15 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_20 : (List.range' 20 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_25 : (List.range' 25 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_30 : (List.range' 30 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_35 : (List.range' 35 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_40 : (List.range' 40 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_45 : (List.range' 45 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_50 : (List.range' 50 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_55 : (List.range' 55 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_60 : (List.range' 60 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_65 : (List.range' 65 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_70 : (List.range' 70 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_75 : (List.range' 75 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_80 : (List.range' 80 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_85 : (List.range' 85 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_90 : (List.range' 90 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_95 : (List.range' 95 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_100 : (List.range' 100 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_105 : (List.range' 105 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_110 : (List.range' 110 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_115 : (List.range' 115 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15_part_120 : (List.range' 120 5).all (fun k => entCheck 15 k && s8Check 15 k) = true := by decide +kernel
private theorem tripleEnt_15 : (List.range' 0 125).all (fun k => entCheck 15 k && s8Check 15 k) = true := by
  exact (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 0 5 120 tripleEnt_15_part_0 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 5 5 115 tripleEnt_15_part_5 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 10 5 110 tripleEnt_15_part_10 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 15 5 105 tripleEnt_15_part_15 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 20 5 100 tripleEnt_15_part_20 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 25 5 95 tripleEnt_15_part_25 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 30 5 90 tripleEnt_15_part_30 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 35 5 85 tripleEnt_15_part_35 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 40 5 80 tripleEnt_15_part_40 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 45 5 75 tripleEnt_15_part_45 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 50 5 70 tripleEnt_15_part_50 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 55 5 65 tripleEnt_15_part_55 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 60 5 60 tripleEnt_15_part_60 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 65 5 55 tripleEnt_15_part_65 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 70 5 50 tripleEnt_15_part_70 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 75 5 45 tripleEnt_15_part_75 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 80 5 40 tripleEnt_15_part_80 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 85 5 35 tripleEnt_15_part_85 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 90 5 30 tripleEnt_15_part_90 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 95 5 25 tripleEnt_15_part_95 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 100 5 20 tripleEnt_15_part_100 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 105 5 15 tripleEnt_15_part_105 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 110 5 10 tripleEnt_15_part_110 (@check_range_add (fun k => entCheck 15 k && s8Check 15 k) 115 5 5 tripleEnt_15_part_115 tripleEnt_15_part_120))))))))))))))))))))))))
private theorem tripleBlock_15_part_0 : (List.range' 0 4).all (liveBlock 15) = true := by decide +kernel
private theorem tripleBlock_15_part_4 : (List.range' 4 4).all (liveBlock 15) = true := by decide +kernel
private theorem tripleBlock_15_part_8 : (List.range' 8 4).all (liveBlock 15) = true := by decide +kernel
private theorem tripleBlock_15_part_12 : (List.range' 12 4).all (liveBlock 15) = true := by decide +kernel
private theorem tripleBlock_15_part_16 : (List.range' 16 4).all (liveBlock 15) = true := by decide +kernel
private theorem tripleBlock_15_part_20 : (List.range' 20 4).all (liveBlock 15) = true := by decide +kernel
private theorem tripleBlock_15_part_24 : (List.range' 24 1).all (liveBlock 15) = true := by decide +kernel
private theorem tripleBlock_15 : (List.range' 0 25).all (liveBlock 15) = true := by
  exact (@check_range_add (liveBlock 15) 0 4 21 tripleBlock_15_part_0 (@check_range_add (liveBlock 15) 4 4 17 tripleBlock_15_part_4 (@check_range_add (liveBlock 15) 8 4 13 tripleBlock_15_part_8 (@check_range_add (liveBlock 15) 12 4 9 tripleBlock_15_part_12 (@check_range_add (liveBlock 15) 16 4 5 tripleBlock_15_part_16 (@check_range_add (liveBlock 15) 20 4 1 tripleBlock_15_part_20 tripleBlock_15_part_24))))))
theorem tripleCheck_15 : tripleCheck 15=true := by
  exact @tripleCheck_join 15 tripleEnt_15 tripleBlock_15
end SigGolfCandidate.T3M.Nonbinary
end

section
namespace SigGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
/-- T51: the r5 groups' (9 <= q < 16) invalid ranks 125 / 126 land on zero words (127: below the code). -/
theorem fault_top_word (q : Nat) (hq : q<16) (h9 : 9≤q) : (lcode (entOff q)).head?=some 0 := by
  interval_cases q <;> decide +kernel
theorem fault_top126_word (q : Nat) (hq : q<16) (h9 : 9≤q) (he : 1024≤entOff q) :
    (lcode (entOff q-1024)).head?=some 0 := by
  interval_cases q <;> first | (norm_num [entOff] at he; done) | decide +kernel
end SigGolfCandidate.T3M.Nonbinary
end
section
namespace SigGolfCandidate.T3M.Nonbinary
open SigGolfCandidate.Legacy SigGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 SigGolfCandidate.Rv
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000
theorem tripleCheck_at (q : Nat) (hq : q<17) (_hn : inl q=false) : tripleCheck q=true := by
  interval_cases q
  exacts [tripleCheck_0, tripleCheck_1, tripleCheck_2, tripleCheck_3, tripleCheck_4, tripleCheck_5,
    tripleCheck_6, tripleCheck_7, tripleCheck_8, tripleCheck_9, tripleCheck_10, tripleCheck_11,
    tripleCheck_12, tripleCheck_13, tripleCheck_14, tripleCheck_15, tripleCheck_16]
theorem inlineGroupCheck_at (q : Nat) (hq : inl q=true) :
    inlineGroupCheck q 0 25=true ∧ inlineGroupCheck q 25 25=true ∧ inlineGroupCheck q 50 25=true ∧
      inlineGroupCheck q 75 25=true ∧ inlineGroupCheck q 100 25=true := by
  simp [inl] at hq
theorem inlineCheck_static_at (q k : Nat) (hq : inl q=true) (_hk : k<125) : inlineCheck q k=true := by
  simp [inl] at hq
theorem entCheck_at (q k : Nat) (hq : q<17) (hn : inl q=false) (hk : k<nRank q) : entCheck q k=true := by
  have h := tripleCheck_at q hq hn
  simp only [tripleCheck,Bool.and_eq_true] at h
  exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.1 k (List.mem_range.mpr hk))).1
theorem static_false_of_row_false (q _k : Nat) (_h : rowInl q _k=false) : inl q=false := rfl
theorem rowInl_lt (q k : Nat) (h : rowInl q k=true) : q<17 := by
  simp only [rowInl, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega
theorem rowInl_cases (q k : Nat) (h : rowInl q k=true) : q≤2 ∨ 9≤q := by
  simp only [rowInl, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega
theorem mx_inl (q : Nat) (hq : inl q=true) : mx q=4 := by simp [inl] at hq
theorem nRank_inl (q : Nat) (hq : inl q=true) : nRank q=125 := by simp [inl] at hq
theorem inlineCheck_at (q k : Nat) (hq : rowInl q k=true) (hk : k<nRank q) : inlineCheck q k=true := by
  have hq16 := rowInl_lt q k hq
  have h := entCheck_at q k hq16 rfl hk
  simpa only [entCheck,hq,if_true] using h
theorem s8Check_at (q k : Nat) (hq : q<17) (hk : k<nRank q) : s8Check q k=true := by
  have h := tripleCheck_at q hq rfl
  simp only [tripleCheck,Bool.and_eq_true] at h
  exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.1 k (List.mem_range.mpr hk))).2
/-- Stage 2B: shared bodies of any group `q < 16` that has a non-inlined rank `(dA, dB, dC)`. -/
theorem blockCheck_at (q dA dB dC : Nat) (hq : q<16) (hn : inl q=false)
    (hA : dA ≤ mx q) (hB : dB ≤ mx q) (hC : dC ≤ mx q)
    (hni : rowInl q (dA + (mx q + 1) * dB + (mx q + 1) ^ 2 * dC) = false) : blockCheck q dB dC=true := by
  have h := tripleCheck_at q (by omega) hn
  simp only [tripleCheck,Bool.and_eq_true] at h
  have h16 : q ≠ 16 := by omega
  have hh : (mx q+1)*dB+dC<nBlock q := by
    unfold nBlock; rw [if_neg h16]
    unfold mx at *
    split_ifs at * <;> nlinarith
  have e1 : ((mx q+1)*dB+dC)/(mx q+1)=dB := by
    unfold mx at *; split_ifs at * <;> omega
  have e2 : ((mx q+1)*dB+dC)%(mx q+1)=dC := by
    unfold mx at *; split_ifs at * <;> omega
  have hb := List.all_eq_true.mp h.2 ((mx q+1)*dB+dC) (List.mem_range.mpr hh)
  have hlive : hasNonInlA q dB dC = true := by
    unfold hasNonInlA
    rw [List.any_eq_true]
    exact ⟨dA, List.mem_range.mpr (by omega), by simp [hni]⟩
  unfold liveBlock at hb
  rw [if_neg h16, e1, e2, if_pos hlive] at hb
  exact hb
theorem guard6Check_at (g raw : Nat) (hg : g<9) (hr : raw<256) : guard6Check g raw=true := by
  have h : guard6All g=true := by
    interval_cases g
    exacts [guard6All_0, guard6All_1, guard6All_2, guard6All_3, guard6All_4, guard6All_5, guard6All_6, guard6All_7,
      guard6All_8]
  exact List.all_eq_true.mp h raw (List.mem_range.mpr hr)
theorem r7GuardCheck_at (k : Nat) (hk : k<126) : r7GuardCheck k=true :=
  List.all_eq_true.mp r7GuardAll_ok k (List.mem_range.mpr hk)
theorem ckGuardCheck_at (ds : Nat) (hd : ds<232) : ckGuardCheck ds=true :=
  List.all_eq_true.mp ckGuardAll_ok ds (List.mem_range.mpr hd)
theorem ckArmCheck_at (d : Nat) (hd : d<6) : ckArmCheck d=true :=
  List.all_eq_true.mp ckArmAll_ok d (List.mem_range.mpr hd)
end SigGolfCandidate.T3M.Nonbinary
end
