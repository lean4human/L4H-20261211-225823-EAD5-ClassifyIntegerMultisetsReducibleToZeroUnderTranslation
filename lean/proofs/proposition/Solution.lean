-- trureturing-ref: 6249a973776f791ad37508d19405cdb8bb8b7b9a
import Target
import D5.S3.Combinatorics.PolynomialTrees.HickersonKleberShiftZero

theorem wishpool_solution : wishpool_target_prop := by
  delta wishpool_target_prop
  intro step A hA amin amax B D H T bound table
  have step_eq : step = HickersonKleber.Step := by
    funext S U
    apply propext
    constructor
    · rintro ⟨a, b, rest, rfl, rfl⟩
      exact HickersonKleber.Step.combine a b rest
    · intro h
      cases h with
      | combine a b rest => exact ⟨a, b, rest, rfl, rfl⟩
  have table_iff (j : ℕ) (q : ℤ) (m : Multiset ℤ) :
      table j q m ↔ HickersonKleber.Table B T D j q m := by
    induction j generalizing q m with
    | zero =>
      change (m ≤ B ∧ 0 ≤ q ∧ q ≤ bound 0 ∧ ∃ b : ℤ, m = {b} ∧ q = T + b) ↔
        HickersonKleber.Table B T D 0 q m
      rw [HickersonKleber.Table] <;> rfl
    | succ j ih =>
      change
        (m ≤ B ∧ 0 ≤ q ∧ q ≤ bound (j + 1) ∧
          (table j q m ∨
            (q = 0 ∧ ∃ u : ℤ, 0 ≤ u ∧ u ≤ bound j ∧
              ∃ m₁ m₂, m₁ + m₂ = m ∧ table j u m₁ ∧ table j u m₂) ∨
            (0 < q ∧ ∃ d e : ℤ, 1 ≤ d ∧ d ≤ e ∧ e ≤ q ∧ d * e = q ∧ d % 2 = e % 2 ∧
              ∃ m₁ m₂, m₁ + m₂ = m ∧
                table j ((e + d) / 2) m₁ ∧ table j ((e - d) / 2) m₂))) ↔
        HickersonKleber.Table B T D (j + 1) q m
      rw [HickersonKleber.Table] <;> simp only [ih, bound, HickersonKleber.valueBound]
  have criterion : HickersonKleber.AuthorUniversal A ↔
      Even A.card ∧ HickersonKleber.Table B T D H 0 B :=
    (HickersonKleber.result A hA).2
  rw [step_eq]
  change HickersonKleber.AuthorUniversal A ↔ Even A.card ∧ table H 0 B
  exact criterion.trans (and_congr_right (fun _ => (table_iff H 0 B).symm))
