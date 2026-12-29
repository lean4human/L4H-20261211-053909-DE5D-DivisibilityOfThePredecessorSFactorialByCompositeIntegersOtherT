import Target

-- Remove the larger factor first so the smaller one still occurs in the factorial.
private theorem pair_dvd_factorial {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ n) :
    a * b ∣ n.factorial := by
  apply dvd_trans _ (Nat.factorial_dvd_factorial hb)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  rw [Nat.factorial_succ, Nat.mul_comm a]
  exact mul_dvd_mul_left _ (Nat.dvd_factorial ha (by omega))

-- Ma and Zhang, Lemma lem:factorial. Choose the least prime factor to order the pair.
theorem wishpool_solution : wishpool_target_prop := by
  intro m hm hcomp hfour
  let a := m.minFac
  let b := m / a
  have ha : 2 ≤ a := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
  have hab : a ≤ b := Nat.minFac_le_div (by omega) hcomp
  have hprod : a * b = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  rcases hab.lt_or_eq with hlt | heq
  · have hb : b < m := by
      calc
        b = 1 * b := (one_mul b).symm
        _ < a * b := Nat.mul_lt_mul_of_pos_right ha (by omega)
        _ = m := hprod
    calc
      m = a * b := hprod.symm
      _ ∣ (m - 1).factorial := pair_dvd_factorial (by omega) hlt (by omega)
  · rw [← heq] at hprod
    have hthree : 3 ≤ a := by
      by_contra! h
      rw [show a = 2 by omega] at hprod
      exact hfour hprod.symm
    have hdouble : 2 * a < m :=
      (Nat.mul_lt_mul_of_pos_right hthree (by omega : 0 < a)).trans_eq hprod
    calc
      m ∣ a * (2 * a) := by
        rw [mul_left_comm, hprod]
        exact dvd_mul_left m 2
      _ ∣ (m - 1).factorial := pair_dvd_factorial (by omega) (by omega) (by omega)
