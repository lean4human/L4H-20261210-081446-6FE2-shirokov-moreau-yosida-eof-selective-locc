import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

abbrev ShirokovSelectiveLOCC.JointMatrix (a b : ℕ) :=
  Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ

noncomputable def ShirokovSelectiveLOCC.traceNorm {a b : ℕ}
    (M : ShirokovSelectiveLOCC.JointMatrix a b) : ℝ :=
  open MatrixOrder in
  RCLike.re (CFC.sqrt (Mᴴ * M)).trace

open scoped CStarAlgebra

abbrev ShirokovSelectiveLOCC.DensityState (n : Type*) [Fintype n] [DecidableEq n] :=
  {ρ : CStarMatrix n n ℂ // 0 ≤ ρ ∧ Matrix.trace ρ = 1}

abbrev ShirokovSelectiveLOCC.Coeff (a b : ℕ) := Matrix (Fin a) (Fin b) ℂ

noncomputable def ShirokovSelectiveLOCC.mass {a b : ℕ} (M : ShirokovSelectiveLOCC.Coeff a b) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (M i j)

abbrev ShirokovSelectiveLOCC.Pure (a b : ℕ) :=
  {M : ShirokovSelectiveLOCC.Coeff a b // ShirokovSelectiveLOCC.mass M = 1}

noncomputable def ShirokovSelectiveLOCC.rankOne {n : Type*} (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec v (star v)

/-- A finite pure-state ensemble with prescribed average density matrix. -/
structure ShirokovSelectiveLOCC.Ensemble {a b : ℕ} (N : ℕ)
    (ρ : ShirokovSelectiveLOCC.DensityState (Fin a × Fin b)) where
  p : Fin N → ℝ
  p_nonneg : ∀ i, 0 ≤ p i
  p_sum : ∑ i, p i = 1
  ψ : Fin N → ShirokovSelectiveLOCC.Pure a b
  average : ∑ i, (p i : ℂ) • ShirokovSelectiveLOCC.rankOne (fun x => (ψ i).val x.1 x.2) =
    CStarMatrix.ofMatrix.symm ρ.val

noncomputable def ShirokovSelectiveLOCC.partialTraceRight {A B : Type*} [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a c => ∑ b, joint (a, b) (c, b)

noncomputable def ShirokovSelectiveLOCC.entropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) : ℝ :=
  -(Matrix.trace (ρ * CFC.log ρ)).re

noncomputable def ShirokovSelectiveLOCC.cost {a b N : ℕ}
    {ρ : ShirokovSelectiveLOCC.DensityState (Fin a × Fin b)}
    (e : ShirokovSelectiveLOCC.Ensemble N ρ) : ℝ :=
  ∑ i, e.p i * ShirokovSelectiveLOCC.entropy
    (CStarMatrix.ofMatrix (ShirokovSelectiveLOCC.partialTraceRight
      (CStarMatrix.ofMatrix (ShirokovSelectiveLOCC.rankOne (fun x => (e.ψ i).val x.1 x.2)))))

/-- Equation (1) with all finite pure-state ensembles. -/
noncomputable def ShirokovSelectiveLOCC.formation {a b : ℕ}
    (ρ : ShirokovSelectiveLOCC.DensityState (Fin a × Fin b)) : ENNReal :=
  ⨅ N, ⨅ e : ShirokovSelectiveLOCC.Ensemble N ρ, ENNReal.ofReal (ShirokovSelectiveLOCC.cost e)

/-- Equation (13) with the unsquared trace norm. -/
noncomputable def ShirokovSelectiveLOCC.envelope {a b : ℕ} (lam : ℝ)
    (ρ : ShirokovSelectiveLOCC.DensityState (Fin a × Fin b)) : ENNReal :=
  ⨅ σ : ShirokovSelectiveLOCC.DensityState (Fin a × Fin b),
    ShirokovSelectiveLOCC.formation σ + ENNReal.ofReal
      (ShirokovSelectiveLOCC.traceNorm
        (CStarMatrix.ofMatrix.symm ρ.val - CStarMatrix.ofMatrix.symm σ.val) / (2 * lam))

/-- Each classical outcome may have several Kraus operators. -/
structure ShirokovSelectiveLOCC.LocalInstrument (d : ℕ) where
  outcomes : ℕ
  krausCount : Fin outcomes → ℕ
  K : (i : Fin outcomes) → Fin (krausCount i) → Matrix (Fin d) (Fin d) ℂ
  complete : ∑ i, ∑ j, (K i j)ᴴ * K i j = 1

/-- A finite tree of local instruments conditioned on the classical history. -/
inductive ShirokovSelectiveLOCC.Protocol (a b : ℕ) where
  | done
  | alice (I : ShirokovSelectiveLOCC.LocalInstrument a)
      (next : Fin I.outcomes → ShirokovSelectiveLOCC.Protocol a b)
  | bob (I : ShirokovSelectiveLOCC.LocalInstrument b)
      (next : Fin I.outcomes → ShirokovSelectiveLOCC.Protocol a b)

/-- Unnormalized leaf matrices in classical outcome order. -/
noncomputable def ShirokovSelectiveLOCC.branchList {a b : ℕ} :
    ShirokovSelectiveLOCC.Protocol a b → ShirokovSelectiveLOCC.JointMatrix a b →
    List (ShirokovSelectiveLOCC.JointMatrix a b)
  | .done, ρ => [ρ]
  | .alice I next, ρ => (List.finRange I.outcomes).flatMap fun i =>
      ShirokovSelectiveLOCC.branchList (next i) (∑ j, Matrix.kronecker (I.K i j) (1 : Matrix (Fin b) (Fin b) ℂ) * ρ *
        (Matrix.kronecker (I.K i j) (1 : Matrix (Fin b) (Fin b) ℂ))ᴴ)
  | .bob I next, ρ => (List.finRange I.outcomes).flatMap fun i =>
      ShirokovSelectiveLOCC.branchList (next i) (∑ j, Matrix.kronecker (1 : Matrix (Fin a) (Fin a) ℂ) (I.K i j) * ρ *
        (Matrix.kronecker (1 : Matrix (Fin a) (Fin a) ℂ) (I.K i j))ᴴ)

/-- Selective monotonicity in positive finite dimensions for finite LOCC protocols on the same space. -/
def wishpool_target_prop : Prop :=
  ∀ (a b : ℕ), 0 < a → 0 < b → ∀ lam : ℝ, 0 < lam →
    ∀ (ρ : ShirokovSelectiveLOCC.DensityState (Fin a × Fin b))
      (T : ShirokovSelectiveLOCC.Protocol a b)
      (N : ℕ) (p : Fin N → ℝ)
      (out : Fin N → ShirokovSelectiveLOCC.DensityState (Fin a × Fin b)),
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      ShirokovSelectiveLOCC.branchList T (CStarMatrix.ofMatrix.symm ρ.val) =
        (List.finRange N).map (fun i => (p i : ℂ) • CStarMatrix.ofMatrix.symm (out i).val) →
      (∑ i, ENNReal.ofReal (p i) * ShirokovSelectiveLOCC.envelope lam (out i)) ≤
        ShirokovSelectiveLOCC.envelope lam ρ
