-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Quantum.Entanglement.MoreauYosidaFormationSelectiveLoccRefutation

open scoped BigOperators
open D5.S3.Quantum.Entanglement

private theorem shirokovFormation_eq {a b : ℕ}
    (ρ : ShirokovSelectiveLOCC.DensityState (Fin a × Fin b)) :
    ShirokovSelectiveLOCC.formation ρ = MoreauYosidaFormationSelectiveLoccRefutation.E_F ρ := by
  unfold ShirokovSelectiveLOCC.formation MoreauYosidaFormationSelectiveLoccRefutation.E_F
  apply le_antisymm
  · refine le_iInf fun N => le_iInf fun e => ?_
    exact iInf_le_of_le N (iInf_le_of_le
      (⟨e.p, e.p_nonneg, e.p_sum, e.ψ, e.average⟩ : ShirokovSelectiveLOCC.Ensemble N ρ) le_rfl)
  · refine le_iInf fun N => le_iInf fun e => ?_
    exact iInf_le_of_le N (iInf_le_of_le
      (⟨e.p, e.p_nonneg, e.p_sum, e.ψ, e.average⟩ :
        MoreauYosidaFormationSelectiveLoccRefutation.Ensemble N ρ) le_rfl)

private theorem shirokovEnvelope_eq {a b : ℕ} (lam : ℝ)
    (ρ : ShirokovSelectiveLOCC.DensityState (Fin a × Fin b)) :
    ShirokovSelectiveLOCC.envelope lam ρ =
      MoreauYosidaFormationSelectiveLoccRefutation.E_F_my lam ρ := by
  unfold ShirokovSelectiveLOCC.envelope MoreauYosidaFormationSelectiveLoccRefutation.E_F_my
  calc
    _ = iInf (fun σ : ShirokovSelectiveLOCC.DensityState (Fin a × Fin b) =>
      MoreauYosidaFormationSelectiveLoccRefutation.E_F σ + ENNReal.ofReal
        (ShirokovSelectiveLOCC.traceNorm
          (CStarMatrix.ofMatrix.symm ρ.val - CStarMatrix.ofMatrix.symm σ.val) / (2 * lam))) := by
      apply iInf_congr
      intro σ
      rw [shirokovFormation_eq]
    _ = _ := rfl

private def shirokovProtocol {a b : ℕ} :
    MoreauYosidaFormationSelectiveLoccRefutation.Protocol a b → ShirokovSelectiveLOCC.Protocol a b
  | .done => .done
  | .alice I next => .alice ⟨I.outcomes, I.krausCount, I.K, I.complete⟩
      (fun i => shirokovProtocol (next i))
  | .bob I next => .bob ⟨I.outcomes, I.krausCount, I.K, I.complete⟩
      (fun i => shirokovProtocol (next i))

private theorem shirokovBranches_eq {a b : ℕ}
    (T : MoreauYosidaFormationSelectiveLoccRefutation.Protocol a b)
    (ρ : ShirokovSelectiveLOCC.JointMatrix a b) :
    ShirokovSelectiveLOCC.branchList (shirokovProtocol T) ρ =
      MoreauYosidaFormationSelectiveLoccRefutation.branchList T ρ := by
  induction T generalizing ρ with
  | done => rfl
  | alice I next ih =>
      simp only [shirokovProtocol, ShirokovSelectiveLOCC.branchList,
        MoreauYosidaFormationSelectiveLoccRefutation.branchList, ih]
  | bob I next ih =>
      simp only [shirokovProtocol, ShirokovSelectiveLOCC.branchList,
        MoreauYosidaFormationSelectiveLoccRefutation.branchList, ih]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hTarget
  apply MoreauYosidaFormationSelectiveLoccRefutation.result
  intro a b ha hb lam hlam ρ T N p out hp hsum hbranches
  calc
    (∑ i, ENNReal.ofReal (p i) * MoreauYosidaFormationSelectiveLoccRefutation.E_F_my lam (out i)) =
        ∑ i, ENNReal.ofReal (p i) * ShirokovSelectiveLOCC.envelope lam (out i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun x : ENNReal => ENNReal.ofReal (p i) * x)
        (shirokovEnvelope_eq lam (out i)).symm
    _ ≤ ShirokovSelectiveLOCC.envelope lam ρ :=
      hTarget a b ha hb lam hlam ρ (shirokovProtocol T) N p out hp hsum
        ((shirokovBranches_eq T _).trans hbranches)
    _ = MoreauYosidaFormationSelectiveLoccRefutation.E_F_my lam ρ :=
      shirokovEnvelope_eq lam ρ
