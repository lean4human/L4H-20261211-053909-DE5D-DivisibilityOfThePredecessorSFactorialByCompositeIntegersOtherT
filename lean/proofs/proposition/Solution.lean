import Target

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro m hm hcomposite hfour
  obtain ⟨a, b, halt, hblt, hab⟩ :=
    (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ m)).mp hcomposite
  have ha : 2 ≤ a := by
    by_contra! h
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> simp_all
  have hb : 2 ≤ b := by
    by_contra! h
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl <;> simp_all
  have hsum : a + b ≤ m - 1 := by
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hb
    have hxy : 0 < x + y := by
      by_contra! h
      have hxzero : x = 0 := by omega
      have hyzero : y = 0 := by omega
      subst x
      subst y
      simp_all
    have hlt : a + b < m := by
      rw [hx, hy] at hab ⊢
      nlinarith [Nat.zero_le (x * y)]
    omega
  rw [← hab]
  exact (Nat.mul_dvd_mul
    (Nat.dvd_factorial (by omega : 0 < a) le_rfl)
    (Nat.dvd_factorial (by omega : 0 < b) le_rfl)).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add a b).trans
        (Nat.factorial_dvd_factorial (hab ▸ hsum)))
