import OMAStatements.S_oeis_a053828

open OMA.S_oeis_a053828 in
theorem OMA.solution : type_of% @OMA.S_oeis_a053828.main := by
  intro n _
  refine ⟨n, fun k hk => ?_⟩
  have := (Nat.lt_pow_self (by norm_num : 1 < 7)).trans_le (Nat.pow_le_pow_right (by norm_num) hk)
  have e := Nat.digits_append_zeroes_append_digits (b := 7) (n := n - 1)
    (k := k - (Nat.digits 7 (n - 1)).length) (by norm_num) one_pos
  rw [Nat.add_sub_cancel' ((Nat.digits_length_le_iff (by norm_num) _).2 (by omega)), mul_one,
    add_comm] at e
  refine ⟨by omega, ?_⟩
  rw [rowEntry, A173527, a, a, ← e]
  simp [add_comm]
