-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.QuantumChannels.ProjectiveTestChannelCompatibilityRefutation

open scoped BigOperators ComplexOrder MatrixOrder
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)
open D5.S3.Quantum.QuantumChannels.ChannelAssemblageLOSRRefutation (IsCPTP)
open D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation (measurementProjector)
open D5.S3.Quantum.QuantumChannels.ProjectiveTestChannelCompatibilityRefutation
  (basisPOVM ChannelCompatible claim result)

private theorem amplification_eq {d : ℕ} {output : Type} [Fintype output]
    (f : MatrixMap (Fin d) output ℂ) (k : ℕ)
    (X : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) :
    MatrixMap.kron f (LinearMap.id : MatrixMap (Fin k) (Fin k) ℂ) X =
      Matrix.of (fun (p q : output × Fin k) =>
        ∑ i : Fin d, ∑ j : Fin d, ∑ r : Fin k, ∑ s : Fin k,
          f (Matrix.single i j 1) p.1 q.1 *
            (Matrix.single r s (1 : ℂ)) p.2 q.2 * X (i, r) (j, s)) := by
  apply Matrix.ext
  rintro ⟨a, r⟩ ⟨b, s⟩
  exact MatrixMap.kron_def f (LinearMap.id : MatrixMap (Fin k) (Fin k) ℂ) X

private theorem cptp_iff {d : ℕ} {output : Type} [Fintype output]
    (f : MatrixMap (Fin d) output ℂ) :
    IsCPTP f ↔
      (∀ (k : ℕ) (X : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ), X.PosSemidef →
        (Matrix.of fun (p q : output × Fin k) =>
          ∑ i : Fin d, ∑ j : Fin d, ∑ r : Fin k, ∑ s : Fin k,
            f (Matrix.single i j 1) p.1 q.1 *
              (Matrix.single r s (1 : ℂ)) p.2 q.2 * X (i, r) (j, s)).PosSemidef) ∧
        (∀ X, (f X).trace = X.trace) := by
  unfold IsCPTP MatrixMap.IsCompletelyPositive MatrixMap.IsPositive
  constructor
  · rintro ⟨h, htrace⟩
    refine ⟨?_, htrace⟩
    intro k X hX
    rw [← amplification_eq f k X]
    exact h k hX
  · rintro ⟨h, htrace⟩
    refine ⟨?_, htrace⟩
    intro k X hX
    rw [amplification_eq f k X]
    exact h k X hX

private theorem zero_dimensional_joint (φ ψ : MatrixMap (Fin 0) (Fin 0) ℂ) :
    ChannelCompatible φ ψ := by
  unfold ChannelCompatible
  refine ⟨0, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k X _
    have hAmp :
        MatrixMap.kron (0 : MatrixMap (Fin 0) (Fin 0 × Fin 0) ℂ)
          (LinearMap.id : MatrixMap (Fin k) (Fin k) ℂ) X = 0 := by
      apply Matrix.ext
      intro a b
      exact Fin.elim0 a.1.1
    change (MatrixMap.kron (0 : MatrixMap (Fin 0) (Fin 0 × Fin 0) ℂ)
      (LinearMap.id : MatrixMap (Fin k) (Fin k) ℂ) X).PosSemidef
    rw [hAmp]
    exact Matrix.PosSemidef.zero
  · intro X
    unfold Matrix.trace
    refine (Finset.sum_eq_zero ?_).trans (Finset.sum_eq_zero ?_).symm
    · intro a _
      exact Fin.elim0 a.1
    · intro a _
      exact Fin.elim0 a
  · intro X
    apply Matrix.ext
    intro a b
    exact Fin.elim0 a
  · intro X
    apply Matrix.ext
    intro a b
    exact Fin.elim0 a

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  apply result
  unfold claim
  intro d φ ψ hφ hψ htests
  cases d with
  | zero => exact zero_dimensional_joint φ ψ
  | succ d =>
    have hJoint := h (Nat.succ d) (Nat.succ_pos d) φ ψ
      ((cptp_iff φ).mp hφ) ((cptp_iff ψ).mp hψ)
    obtain ⟨J, hJ, hleft, hright⟩ := hJoint (fun U V => by
      obtain ⟨hA, hB, G, hG, hrow, hcol⟩ := htests U V
      refine ⟨basisPOVM φ U, basisPOVM ψ V, ?_, ?_, hA, hB, G, hG, hrow, hcol⟩
      · intro i X
        change (φ.dual (measurementProjector U i) * X).trace =
          (measurementProjector U i * φ X).trace
        rw [Matrix.trace_mul_comm, ← MatrixMap.Dual.trace_eq, Matrix.trace_mul_comm]
      · intro i X
        change (ψ.dual (measurementProjector V i) * X).trace =
          (measurementProjector V i * ψ X).trace
        rw [Matrix.trace_mul_comm, ← MatrixMap.Dual.trace_eq, Matrix.trace_mul_comm])
    exact ⟨J, (cptp_iff J).mpr hJ, hleft, hright⟩
