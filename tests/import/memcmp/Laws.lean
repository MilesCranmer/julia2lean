import Functions

#print string_lt
#print string_cmp
#print string_isless
#print string_eq
#print string_prefix
#check string_lt.agrees
#check string_cmp.agrees
#check string_isless.agrees
#check string_eq.agrees
#check string_prefix.agrees
#print axioms string_lt.agrees
#print axioms string_cmp.agrees
#print axioms string_isless.agrees
#print axioms string_eq.agrees
#print axioms string_prefix.agrees

theorem earlier : string_cmp "aaaaaaaaaaaaaaa" "aaazaaaaaaaaaaa" = -1 := by decide +kernel
theorem not_always_earlier : ¬∀ (a b : String), string_cmp a b = -1 := by refute
