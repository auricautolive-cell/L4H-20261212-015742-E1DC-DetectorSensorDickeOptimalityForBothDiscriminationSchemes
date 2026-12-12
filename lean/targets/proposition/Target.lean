import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (θ : ℝ),
    let q : ℕ := (n + 1) / 2
    let threshold := Real.arccos (-(((q : ℝ) - 1) / q)) / 2
    ((0 < θ ∧ θ ≤ threshold) ∨ (Real.pi - threshold ≤ θ ∧ θ < Real.pi)) →
    let Word := Fin n → Bool
    let State := Word → ℂ
    let Operator := Matrix Word Word ℂ
    let Measurement := Fin n → Operator
    let first : Fin n := ⟨0, Nat.zero_lt_of_lt hn⟩
    let second : Fin n := ⟨1, Nat.lt_of_add_left_lt hn⟩
    let weight := fun x : Word =>
      (Finset.univ.filter (fun i : Fin n => x i = true)).card
    let layer := fun k : ℕ => Finset.univ.filter (fun x : Word => weight x = k)
    let ratio := fun k : ℕ =>
      let same := ((layer k).filter (fun x => x first = x second)).card
      let different := ((layer k).filter (fun x => x first ≠ x second)).card
      ((same : ℝ) + Real.cos (2 * θ) * different) / ((same : ℝ) + different)
    let normalized := fun ψ : State =>
      Finset.univ.sum (fun x : Word => Complex.normSq (ψ x)) = 1
    let fired := fun (ψ : State) (i : Fin n) (x : Word) =>
      Complex.exp ((if x i then 1 else -1) * (θ : ℂ) * Complex.I) * ψ x
    let probability := fun (v : State) (effect : Operator) =>
      (Finset.univ.sum (fun x : Word => star (v x) * (Matrix.mulVec effect v) x)).re
    let positive := fun (effect : Operator) =>
      (∀ x y : Word, effect x y = star (effect y x)) ∧
        (∀ v : State, 0 ≤ probability v effect)
    let total := fun M : Measurement => Finset.univ.sum M
    let ordinary := fun M : Measurement =>
      (∀ i : Fin n, positive (M i)) ∧ total M = (1 : Operator)
    let unambiguous := fun (ψ : State) (M : Measurement) =>
      (∀ i : Fin n, positive (M i)) ∧ positive ((1 : Operator) - total M) ∧
        (∀ i j : Fin n, i ≠ j → probability (fired ψ i) (M j) = 0)
    let success := fun (ψ : State) (M : Measurement) =>
      (1 / (n : ℝ)) * Finset.univ.sum (fun i : Fin n => probability (fired ψ i) (M i))
    ∀ l : ℕ, l ≤ n → (∀ k : ℕ, k ≤ n → ratio l ≤ ratio k) →
      ∀ φ : State, normalized φ →
        (∀ x : Word, Complex.normSq (φ x) =
          if weight x = l then 1 / (n.choose l : ℝ) else 0) →
        ∃ minimumError unambiguousOptimum : Measurement,
          ordinary minimumError ∧ unambiguous φ unambiguousOptimum ∧
            (∀ ψ : State, normalized ψ → ∀ M : Measurement,
              (ordinary M → success ψ M ≤ success φ minimumError) ∧
              (unambiguous ψ M → success ψ M ≤ success φ unambiguousOptimum))
