import ContactSynergy
open PHYS437.ContactSynergy

example :
    gamma (1/4) 4 7 5 (3/2) = 377/432 := by
  have witness : gamma (1/4) 4 7 5 (3/2) = 145/184 := by norm_num [gamma]
  have _excluded : ¬ (gamma (1/4) 4 7 5 (3/2) = 377/432) := by rw [witness]; norm_num
  exact witness

#check Nat
