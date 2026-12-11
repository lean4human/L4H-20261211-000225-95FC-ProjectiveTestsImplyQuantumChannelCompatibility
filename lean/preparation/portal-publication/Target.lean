import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  let isChannel (d : ℕ) (output : Type) [Fintype output]
      (f : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix output output ℂ) : Prop :=
    (∀ (k : ℕ) (X : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ), X.PosSemidef →
      (Matrix.of fun (p q : output × Fin k) =>
        ∑ i : Fin d, ∑ j : Fin d, ∑ r : Fin k, ∑ s : Fin k,
          f (Matrix.single i j 1) p.1 q.1 *
            (Matrix.single r s (1 : ℂ)) p.2 q.2 * X (i, r) (j, s)).PosSemidef) ∧
      (∀ X, (f X).trace = X.trace)
  ∀ (d : ℕ), 0 < d →
    let isPOVM (outcomes : Type) [Fintype outcomes]
        (M : outcomes → Matrix (Fin d) (Fin d) ℂ) : Prop :=
      (∀ i, (M i).PosSemidef) ∧ (∑ i, M i) = 1
    let projector (U : Matrix.unitaryGroup (Fin d) ℂ) (i : Fin d) :
        Matrix (Fin d) (Fin d) ℂ :=
      Matrix.vecMulVec (fun a => U.val a i) (star (fun a => U.val a i))
    let isAdjointImage (f : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
        (U : Matrix.unitaryGroup (Fin d) ℂ) (M : Fin d → Matrix (Fin d) (Fin d) ℂ) : Prop :=
      ∀ i X, (M i * X).trace = (projector U i * f X).trace
    ∀ (φ ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ),
      isChannel d (Fin d) φ → isChannel d (Fin d) ψ →
      (∀ U V : Matrix.unitaryGroup (Fin d) ℂ,
        ∃ A B : Fin d → Matrix (Fin d) (Fin d) ℂ,
          isAdjointImage φ U A ∧ isAdjointImage ψ V B ∧
          isPOVM (Fin d) A ∧ isPOVM (Fin d) B ∧
          ∃ G : Fin d × Fin d → Matrix (Fin d) (Fin d) ℂ,
            isPOVM (Fin d × Fin d) G ∧
            (∀ i, (∑ j, G (i, j)) = A i) ∧
            (∀ j, (∑ i, G (i, j)) = B j)) →
      ∃ J : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
        isChannel d (Fin d × Fin d) J ∧
        (∀ X, (fun a c => ∑ b : Fin d, J X (a, b) (c, b)) = φ X) ∧
        (∀ X, (fun b e => ∑ a : Fin d, J X (a, b) (a, e)) = ψ X)
