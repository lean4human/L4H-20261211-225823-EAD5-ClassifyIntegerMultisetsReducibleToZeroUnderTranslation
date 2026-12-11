import Mathlib

def wishpool_target_prop : Prop :=
  let step : Multiset ℤ → Multiset ℤ → Prop :=
    fun S U =>
      ∃ (a b : ℤ) (rest : Multiset ℤ),
        S = (a ::ₘ b ::ₘ rest) ∧ U = (|a ^ 2 - b ^ 2| ::ₘ rest)
  ∀ (A : Multiset ℤ) (hA : A ≠ 0),
    let amin := A.toFinset.min' (by simpa using hA)
    let amax := A.toFinset.max' (by simpa using hA)
    let B := A.map (fun a => -amin + a)
    let D := amax - amin
    let H := A.card / 2
    let T : ℤ := 1 + (2 * (D + 1)) ^ (2 ^ (H - 1))
    let bound : ℕ → ℤ := fun j => (T + D) ^ (2 ^ j)
    let table : ℕ → ℤ → Multiset ℤ → Prop :=
      Nat.rec (motive := fun _ => ℤ → Multiset ℤ → Prop)
        (fun q m =>
          m ≤ B ∧ 0 ≤ q ∧ q ≤ bound 0 ∧
            ∃ b : ℤ, m = {b} ∧ q = T + b)
        (fun j prev q m =>
          m ≤ B ∧ 0 ≤ q ∧ q ≤ bound (j + 1) ∧
            (prev q m ∨
              (q = 0 ∧ ∃ u : ℤ, 0 ≤ u ∧ u ≤ bound j ∧
                ∃ m₁ m₂, m₁ + m₂ = m ∧ prev u m₁ ∧ prev u m₂) ∨
              (0 < q ∧ ∃ d e : ℤ, 1 ≤ d ∧ d ≤ e ∧ e ≤ q ∧ d * e = q ∧ d % 2 = e % 2 ∧
                ∃ m₁ m₂, m₁ + m₂ = m ∧
                  prev ((e + d) / 2) m₁ ∧ prev ((e - d) / 2) m₂)))
    (∀ n : ℤ, IsLeast {q : ℤ | Relation.ReflTransGen step (A.map (fun a => n + a)) {q}} 0) ↔
      Even A.card ∧ table H 0 B
