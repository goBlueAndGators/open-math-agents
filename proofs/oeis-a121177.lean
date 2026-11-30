import OMAStatements.S_oeis_a121177

theorem OMA.solution : type_of% @OMA.S_oeis_a121177.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold OMA.S_oeis_a121177.a OMA.S_oeis_a121177.m
  have hneg : (-1 : ℚ) ^ (2 * (k + 1)) = 1 := by
    rw [pow_mul]
    norm_num
  have hdiv : 2 * (k + 1) / 2 = k + 1 := by omega
  rw [hneg, hdiv]
  have hexp : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by
    push_cast
    ring
  rw [hexp, zpow_natCast, pow_succ]
  ring
