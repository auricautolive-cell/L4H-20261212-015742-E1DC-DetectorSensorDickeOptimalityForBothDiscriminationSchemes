-- trureturing-ref: 4d129b0d1a72da9680c7109263cfb6d6f8742c90
import Target
import DickeTargetBridge
import D5.S3.Quantum.Measurement.DetectorSensorDickeOptimality

open D5.S3.Quantum.Entanglement.TriangleIndependentSourceNoise

theorem DickeBridge.prior_ratio (n k : ℕ) (θ : ℝ) (a b : Fin n) :
    DickeFiringGram.layerRatio θ a b k =
      ((D5.S3.Quantum.Measurement.DetectorSensorDickeOptimality.rCount n a b k : ℝ) +
        Real.cos (2 * θ) * D5.S3.Quantum.Measurement.DetectorSensorDickeOptimality.lCount n a b k) /
      ((D5.S3.Quantum.Measurement.DetectorSensorDickeOptimality.rCount n a b k : ℝ) +
        D5.S3.Quantum.Measurement.DetectorSensorDickeOptimality.lCount n a b k) := by
  have filter_layer (p : (Fin n → Bool) → Prop) [DecidablePred p] :
      (DickeFiringGram.layer n k).filter p =
        Finset.univ.filter (fun x => DickeFiringGram.weight x = k ∧ p x) := by
    ext x
    simp only [DickeFiringGram.layer, Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [DickeFiringGram.layerRatio,
    D5.S3.Quantum.Measurement.DetectorSensorDickeOptimality.rCount,
    D5.S3.Quantum.Measurement.DetectorSensorDickeOptimality.lCount]
  rw [filter_layer, filter_layer]
  rfl

theorem DickeBridge.minimum_error : DickeBridge.MinimumErrorPrior := by
  dsimp only [DickeBridge.MinimumErrorPrior]
  intro n hn θ hθ l hl hm φ hφ ψ hψ M hM
  let a : Fin n := ⟨0, Nat.zero_lt_of_lt hn⟩
  let b : Fin n := ⟨1, Nat.lt_of_add_left_lt hn⟩
  let P : LocalPOVM (Fin n → Bool) (Fin n) := ⟨M, hM.1, hM.2⟩
  have hbest (k : ℕ) (hk : k ≤ n) :=
    hm k hk
  simp only [DickeBridge.prior_ratio] at hbest
  obtain ⟨N, hN⟩ := D5.S3.Quantum.Measurement.DetectorSensorDickeOptimality.result
    n hn θ hθ l hl (fun k hk => hbest k hk) φ hφ ψ hψ P
  exact ⟨N.effect, ⟨N.positive, N.complete⟩, hN⟩

theorem wishpool_solution : wishpool_target_prop :=
  DickeBridge.from_prior DickeBridge.minimum_error
