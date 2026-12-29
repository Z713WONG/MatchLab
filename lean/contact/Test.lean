import ContactSynergy
open PHYS437.ContactSynergy
example : gamma (1/4) 4 7 5 (3/2) = 145/184 := by norm_num [gamma]
example : gamma 0 0 0 0 0 = 1 := by norm_num [gamma]
example : gamma 1 1 3 3 8 = 1 := by norm_num [gamma]
example : threshold 3 1 (1/2) = 3/2 := by norm_num [threshold]
example : angularMass 2 > 0 := by rw [clamp_mass]; norm_num
