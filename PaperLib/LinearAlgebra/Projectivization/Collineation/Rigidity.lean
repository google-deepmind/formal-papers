module

public import PaperLib.LinearAlgebra.Projectivization.Collineation.FundamentalTheorem

/-!
# Scalar Rigidity for Semilinear Projective Maps and Dimension-Sharpness Witnesses

Automorphism and up-to-unit scalar rigidity for semilinear equivalences inducing the same
projective map (`Projectivization.eq_units_smul_of_semilinearMapEquiv_eq` when
`2 ≤ Module.rank K V`, and fixed-homomorphism `Projectivization.semilinearMapEquiv_eq_iff` in all
ranks), together with the rank `≤ 2` collineation criterion
`Projectivization.isCollineation_of_rank_le_two`, the concrete non-vacuity witness
`Projectivization.isCollineation_mapEquiv_shearFinThree` on `Fin 3 → ℚ`, and the
`Fin 2 → ℚ` dimension-sharpness counterexample
`Projectivization.not_exists_semilinearEquiv_swapFinTwoRat`.

## Main declarations

* `Projectivization.eq_units_smul_of_semilinearMapEquiv_eq`,
  `Projectivization.semilinearMapEquiv_eq_iff`:
  rigidity of the field isomorphism and up-to-unit uniqueness of `f : V ≃ₛₗ[σ] W` for
  `2 ≤ Module.rank K V`, plus fixed-automorphism equivalence in arbitrary rank.
* `Projectivization.isCollineation_of_rank_le_two`:
  every bijection between projective spaces of rank at most `2` is a collineation.
* `Projectivization.shearFinThree`, `Projectivization.shearFinThree_apply`,
  `Projectivization.shearFinThree_symm_apply`,
  `Projectivization.isCollineation_mapEquiv_shearFinThree`:
  non-identity collineation witness on `Fin 3 → ℚ` satisfying `3 ≤ Module.rank` and uniqueness.
* `Projectivization.swapFinTwoRat`, `Projectivization.isCollineation_swapFinTwoRat`,
  `Projectivization.not_exists_semilinearMapEquiv_swapFinTwoRat`,
  `Projectivization.not_exists_semilinearEquiv_swapFinTwoRat`:
  point-swap collineation on `ℙ ℚ (Fin 2 → ℚ)` not induced by any semilinear equivalence.

## References

* Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić, Svetlana Zhilina, *What does
  Birkhoff-James orthogonality know about the norm?*, arXiv:2109.09414 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

section ScalarUniqueness

variable {K L V W : Type*} [Field K] [Field L] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module L W]

private lemma linearIndependent_pair_of_notMem_rigidity {R E : Type*} [DivisionRing R]
    [AddCommGroup E] [Module R E] {v u : E} (hv : v ≠ 0) (hu : u ∉ R ∙ v) :
    LinearIndependent R ![v, u] := by
  rw [linearIndependent_fin2]
  refine ⟨fun h ↦ by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    exact hu (h ▸ Submodule.zero_mem _), fun a ha ↦ ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
  by_cases ha0 : a = 0
  · rw [ha0, zero_smul] at ha; exact hv ha.symm
  · exact hu (by
      rw [show u = a⁻¹ • v from by rw [← ha, inv_smul_smul₀ ha0]]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

/-- **Scalar and Automorphism Rigidity**: when `2 ≤ Module.rank K V`, any two semilinear
equivalences `f₁ : V ≃ₛₗ[σ₁] W` and `f₂ : V ≃ₛₗ[σ₂] W` inducing the same projective map satisfy
`σ₁ = σ₂` and differ by a unique nonzero scalar `u : Lˣ`. -/
theorem eq_units_smul_of_semilinearMapEquiv_eq
    {σ₁ : K →+* L} {τ₁ : L →+* K} [RingHomInvPair σ₁ τ₁] [RingHomInvPair τ₁ σ₁]
    {σ₂ : K →+* L} {τ₂ : L →+* K} [RingHomInvPair σ₂ τ₂] [RingHomInvPair τ₂ σ₂]
    (hV : 2 ≤ Module.rank K V) {f₁ : V ≃ₛₗ[σ₁] W} {f₂ : V ≃ₛₗ[σ₂] W}
    (heq : ∀ p : ℙ K V, semilinearMapEquiv f₁ p = semilinearMapEquiv f₂ p) :
    σ₁ = σ₂ ∧ ∃! u : Lˣ, ∀ v : V, f₂ v = (u : L) • f₁ v := by
  let g : V →+ V := AddMonoidHom.comp f₁.symm.toAddEquiv.toAddMonoidHom f₂.toAddEquiv.toAddMonoidHom
  have hg_apply : ∀ v : V, g v = f₁.symm (f₂ v) := fun _ ↦ rfl
  have hscalar_at : ∀ {v : V} (hv : v ≠ 0), ∃ c : Kˣ, g v = (c : K) • v := fun {v} hv ↦ by
    have hp := heq (mk K v hv)
    rw [semilinearMapEquiv_mk, semilinearMapEquiv_mk] at hp
    obtain ⟨d, hd⟩ := (mk_eq_mk_iff L _ _ _ _).mp hp.symm
    have hgd : g v = (τ₁ (d : L)) • v := by
      rw [hg_apply, ← hd, Units.smul_def, f₁.symm.map_smulₛₗ, f₁.symm_apply_apply]
    have hτd : τ₁ (d : L) ≠ 0 := fun hz ↦ d.ne_zero <| by
      have h0 := congrArg σ₁ hz; rwa [RingHomInvPair.comp_apply_eq₂, map_zero] at h0
    exact ⟨Units.mk0 (τ₁ (d : L)) hτd, hgd⟩
  obtain ⟨bv, hbv⟩ := Module.le_rank_iff.mp hV
  let v₀ := bv 0; let v₁ := bv 1
  have hli01 : LinearIndependent K ![v₀, v₁] := by
    convert hbv using 1; ext i; fin_cases i <;> rfl
  have hv₀ : v₀ ≠ 0 := hli01.ne_zero 0; have hv₁ : v₁ ≠ 0 := hli01.ne_zero 1
  have hindep_eq : ∀ {u v : V} (hu : u ≠ 0) (hv : v ≠ 0), LinearIndependent K ![u, v] →
      ∀ (cu cv : Kˣ), g u = (cu : K) • u → g v = (cv : K) • v → cu = cv := by
    intro u v hu hv hli cu cv hcu hcv
    have huv : u + v ≠ 0 := fun h ↦ one_ne_zero <|
      Fintype.linearIndependent_iff.mp hli ![1, 1]
        (by rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
            exact h) 0
    obtain ⟨cuv, hcuv⟩ := hscalar_at huv
    have hsum : ((cuv : K) - (cu : K)) • u + ((cuv : K) - (cv : K)) • v = 0 := by
      calc ((cuv : K) - (cu : K)) • u + ((cuv : K) - (cv : K)) • v
        _ = (cuv : K) • (u + v) - ((cu : K) • u + (cv : K) • v) := by
            simp only [sub_smul, smul_add]; abel
        _ = g (u + v) - (g u + g v) := by rw [hcuv, hcu, hcv]
        _ = 0 := by rw [g.map_add, sub_self]
    have h0 := Fintype.linearIndependent_iff.mp hli ![(cuv : K) - (cu : K), (cuv : K) - (cv : K)]
      (by rw [Fin.sum_univ_two]; exact hsum)
    exact Units.ext ((sub_eq_zero.mp (h0 0)).symm.trans (sub_eq_zero.mp (h0 1)))
  obtain ⟨c₀, hc₀⟩ := hscalar_at hv₀
  obtain ⟨c₁, hc₁⟩ := hscalar_at hv₁
  have hc01 : c₀ = c₁ := hindep_eq hv₀ hv₁ hli01 c₀ c₁ hc₀ hc₁
  have hg_all : ∀ v : V, g v = (c₀ : K) • v := fun v ↦ by
    by_cases hv : v = 0
    · subst hv; rw [g.map_zero, smul_zero]
    · obtain ⟨c, hc⟩ := hscalar_at hv
      by_cases hli : LinearIndependent K ![v₀, v]
      · rw [hc, hindep_eq hv₀ hv hli c₀ c hc₀ hc]
      · rw [linearIndependent_fin2] at hli; push Not at hli
        obtain ⟨a, ha⟩ := hli hv
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
        have hli1v : LinearIndependent K ![v₁, v] := by
          rw [linearIndependent_fin2]; refine ⟨by simpa using hv, fun b hb ↦ ?_⟩
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb
          have ha0 : a ≠ 0 := by rintro rfl; rw [zero_smul] at ha; exact hv₀ ha.symm
          have h0 := Fintype.linearIndependent_iff.mp hli01 ![b, -a]
            (by rw [Fin.sum_univ_two]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul]
                rw [← ha, ← hb, smul_smul, smul_smul, mul_comm b a, add_neg_cancel]) 1
          exact ha0 (neg_eq_zero.mp h0)
        have hc1_eq : c₁ = c := hindep_eq hv₁ hv hli1v c₁ c hc₁ hc
        rw [hc, hc01, hc1_eq]
  let u : Lˣ := Units.map σ₁.toMonoidHom c₀
  have hu_eq : ∀ v : V, f₂ v = (u : L) • f₁ v := fun v ↦ by
    have hgv := hg_apply v; rw [hg_all v] at hgv
    have happly := congrArg f₁ hgv
    rw [f₁.apply_symm_apply, f₁.map_smulₛₗ] at happly
    exact happly.symm
  have hw₀ : f₁ v₀ ≠ 0 := map_zero f₁ ▸ f₁.injective.ne hv₀
  have hσ : σ₁ = σ₂ := by
    ext a
    have h1 := hu_eq (a • v₀)
    rw [f₂.map_smulₛₗ, hu_eq v₀, f₁.map_smulₛₗ, smul_smul, smul_smul,
      mul_comm (u : L) (σ₁ a)] at h1
    exact ((mul_left_injective₀ u.ne_zero) (smul_left_injective L hw₀ h1)).symm
  refine ⟨hσ, u, hu_eq, fun u' hu' ↦ ?_⟩
  exact Units.ext (smul_left_injective L hw₀ ((hu' v₀).symm.trans (hu_eq v₀)))

/-- Over fields `K` and `L`, two `σ`-semilinear equivalences `f₁, f₂ : V ≃ₛₗ[σ] W` induce the same
projective equivalence if and only if they differ by a nonzero scalar `u : Lˣ` (unconditionally in
any rank). -/
theorem semilinearMapEquiv_eq_iff
    {σ : K →+* L} {τ : L →+* K} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (f₁ f₂ : V ≃ₛₗ[σ] W) :
    semilinearMapEquiv f₁ = semilinearMapEquiv f₂ ↔ ∃ u : Lˣ, ∀ v : V, f₂ v = (u : L) • f₁ v := by
  constructor
  · intro heq
    by_cases hV2 : 2 ≤ Module.rank K V
    · obtain ⟨_, u, hu, _⟩ := eq_units_smul_of_semilinearMapEquiv_eq hV2 (Equiv.congr_fun heq)
      exact ⟨u, hu⟩
    · have hV1 : Module.rank K V ≤ 1 := by
        rw [rank_le_one_iff]
        by_cases hnt : ∃ v₀ : V, v₀ ≠ 0
        · obtain ⟨v₀, hv₀⟩ := hnt
          refine ⟨v₀, fun v ↦ ?_⟩
          by_contra! hnot
          have hli : LinearIndependent K ![v₀, v] :=
            linearIndependent_pair_of_notMem_rigidity hv₀ fun hmem ↦ by
              obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
              exact hnot r hr
          exact hV2 (Module.le_rank_iff.mpr ⟨![v₀, v], hli⟩)
        · push Not at hnt; exact ⟨0, fun v ↦ ⟨0, by simp [hnt v]⟩⟩
      obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp hV1
      by_cases hv₀0 : v₀ = 0
      · exact ⟨1, fun v ↦ by obtain ⟨a, rfl⟩ := hv₀ v; simp [hv₀0]⟩
      · have hmk := Equiv.congr_fun heq (mk K v₀ hv₀0)
        rw [semilinearMapEquiv_mk, semilinearMapEquiv_mk] at hmk
        obtain ⟨u, hu⟩ := (mk_eq_mk_iff L _ _ _ _).mp hmk.symm
        refine ⟨u, fun v ↦ ?_⟩
        obtain ⟨a, rfl⟩ := hv₀ v
        rw [f₂.map_smulₛₗ, ← hu, Units.smul_def, f₁.map_smulₛₗ, smul_smul, smul_smul, mul_comm]
  · rintro ⟨u, hu⟩
    ext p; induction p using ind with | h v hv =>
    rw [semilinearMapEquiv_mk, semilinearMapEquiv_mk, mk_eq_mk_iff]
    exact ⟨u⁻¹, by rw [Units.smul_def, hu v, smul_smul, Units.inv_mul, one_smul]⟩

end ScalarUniqueness

section Witnesses

private lemma joinLine_eq_top_of_rank_le_two {R E : Type*} [DivisionRing R] [AddCommGroup E]
    [Module R E] (hR : Module.rank R E ≤ 2) {p q : ℙ R E} (hpq : p ≠ q) :
    joinLine p q = ⊤ := by
  have hfin : Module.Finite R E := Module.rank_lt_aleph0_iff.mp (hR.trans_lt (by simp))
  have hle : Module.finrank R E ≤ 2 := Module.finrank_le_of_rank_le hR
  have h2 : Module.finrank R (joinLine p q).submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr hpq
  have hsub_le : Module.finrank R (joinLine p q).submodule ≤ Module.finrank R E :=
    Submodule.finrank_le _
  apply Subspace.submodule.injective; rw [Subspace.submodule.map_top]
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- In projective spaces of dimension at most `1` (`Module.rank ≤ 2`), every bijection
`T : ℙ K V ≃ ℙ L W` is a collineation, because every line through two distinct points is `⊤`. -/
theorem isCollineation_of_rank_le_two {K L V W : Type*} [DivisionRing K] [DivisionRing L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
    (hV : Module.rank K V ≤ 2) (hW : Module.rank L W ≤ 2) (T : ℙ K V ≃ ℙ L W) :
    IsCollineation T := by
  intro p q r
  by_cases hpq : p = q
  · subst hpq; simp only [mem_joinLine_self_iff, T.apply_eq_iff_eq]
  · have h1 := joinLine_eq_top_of_rank_le_two hV hpq
    have h2 := joinLine_eq_top_of_rank_le_two hW (fun h ↦ hpq (T.injective h))
    rw [h1, h2, ← SetLike.mem_coe, ← SetLike.mem_coe, Subspace.coe_top, Subspace.coe_top]
    simp

/-- Concrete `ℚ`-linear shear `(x₀, x₁, x₂) ↦ (x₀ + x₁, x₁, x₂)` on `Fin 3 → ℚ`. -/
def shearFinThree : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v := ![v 0 + v 1, v 1, v 2]
  map_add' u v := by ext i; fin_cases i <;> simp [add_add_add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_add]
  invFun v := ![v 0 - v 1, v 1, v 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- Evaluating `shearFinThree` on `v : Fin 3 → ℚ`. -/
@[simp, grind =] theorem shearFinThree_apply (v : Fin 3 → ℚ) :
    shearFinThree v = ![v 0 + v 1, v 1, v 2] := rfl

/-- Evaluating `shearFinThree.symm` on `v : Fin 3 → ℚ`. -/
@[simp, grind =] theorem shearFinThree_symm_apply (v : Fin 3 → ℚ) :
    shearFinThree.symm v = ![v 0 - v 1, v 1, v 2] := rfl

/-- Non-vacuity witness on `Fin 3 → ℚ`: `mapEquiv shearFinThree` is a non-identity collineation
satisfying `3 ≤ Module.rank ℚ (Fin 3 → ℚ)`, and any semilinear equivalence recovered by
`IsCollineation.exists_semilinearEquiv` has trivial field automorphism and agrees with
`shearFinThree` up to a rational unit. -/
theorem isCollineation_mapEquiv_shearFinThree :
    3 ≤ Module.rank ℚ (Fin 3 → ℚ) ∧
      IsCollineation (mapEquiv shearFinThree) ∧
      mapEquiv shearFinThree ≠ Equiv.refl _ ∧
      ∀ (σ : ℚ ≃+* ℚ) (f : (Fin 3 → ℚ) ≃ₛₗ[σ.toRingHom] (Fin 3 → ℚ)),
        mapEquiv shearFinThree = semilinearMapEquiv f →
          σ = RingEquiv.refl ℚ ∧ ∃! u : ℚˣ, ∀ v, f v = (u : ℚ) • shearFinThree v := by
  have hrank : Module.rank ℚ (Fin 3 → ℚ) = 3 := by simp
  have hV3 : 3 ≤ Module.rank ℚ (Fin 3 → ℚ) := by rw [hrank]
  have hV2 : 2 ≤ Module.rank ℚ (Fin 3 → ℚ) := by rw [hrank]; exact_mod_cast (by decide : 2 ≤ 3)
  refine ⟨hV3, IsCollineation.mapEquiv shearFinThree, fun heq ↦ ?_, fun σ f hf ↦ ?_⟩
  · have h01 : (![0, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun h ↦ by
      have h1 := congrFun h 1; simp at h1
    have hpt := Equiv.congr_fun heq (mk ℚ ![0, 1, 0] h01)
    rw [mapEquiv_mk, Equiv.refl_apply] at hpt
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff ℚ _ _ _ _).mp hpt
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp at h0 h1
  · have hf' : ∀ p, semilinearMapEquiv (shearFinThree : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) p =
        semilinearMapEquiv f p := fun p ↦ by rw [← mapEquiv_def]; exact Equiv.congr_fun hf p
    obtain ⟨hσ, u, hu, huniq⟩ := eq_units_smul_of_semilinearMapEquiv_eq hV2 hf'
    exact ⟨RingEquiv.ext fun q ↦ (RingHom.congr_fun hσ q).symm, u, hu, huniq⟩

private lemma vecFinTwo_ne_zero {a b : ℚ} (h : a ≠ 0 ∨ b ≠ 0) :
    (![a, b] : Fin 2 → ℚ) ≠ 0 := fun hz ↦
  h.elim (fun ha ↦ ha (by simpa using congrFun hz 0))
    (fun hb ↦ hb (by simpa using congrFun hz 1))

/-- Projective swap of `[1 : 0]` and `[0 : 1]` in `ℙ ℚ (Fin 2 → ℚ)`. -/
noncomputable def swapFinTwoRat : ℙ ℚ (Fin 2 → ℚ) ≃ ℙ ℚ (Fin 2 → ℚ) := by
  classical
  exact Equiv.swap (mk ℚ ![1, 0] (by intro h; simpa using congrFun h 0))
    (mk ℚ ![0, 1] (by intro h; simpa using congrFun h 1))

/-- Dimension-sharpness witness part 1: `Module.rank ℚ (Fin 2 → ℚ) = 2 < 3` and
`swapFinTwoRat` is a collineation of `ℙ ℚ (Fin 2 → ℚ)`. -/
theorem isCollineation_swapFinTwoRat :
    Module.rank ℚ (Fin 2 → ℚ) = 2 ∧ IsCollineation swapFinTwoRat := by
  have hr : Module.rank ℚ (Fin 2 → ℚ) = 2 := by simp
  exact ⟨hr, isCollineation_of_rank_le_two hr.le hr.le swapFinTwoRat⟩

private lemma not_exists_semilinear_of_swapFinTwoRat
    {σ : ℚ →+* ℚ} {τ : ℚ →+* ℚ} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (f : (Fin 2 → ℚ) ≃ₛₗ[σ] (Fin 2 → ℚ))
    (hf : ∀ p : ℙ ℚ (Fin 2 → ℚ), swapFinTwoRat p = semilinearMapEquiv f p) : False := by
  classical
  let pt : ∀ (a b : ℚ), a ≠ 0 ∨ b ≠ 0 → ℙ ℚ (Fin 2 → ℚ) := fun a b h ↦
    mk ℚ ![a, b] (vecFinTwo_ne_zero h)
  let p₀ := pt 1 0 (Or.inl one_ne_zero); let p₁ := pt 0 1 (Or.inr one_ne_zero)
  let p₂ := pt 1 1 (Or.inl one_ne_zero); let p₃ := pt 1 2 (Or.inl one_ne_zero)
  have hswap : swapFinTwoRat = Equiv.swap p₀ p₁ := rfl
  have hp_ne : ∀ (a₁ b₁ a₂ b₂ : ℚ) (h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0) (h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0),
      a₁ * b₂ ≠ a₂ * b₁ → pt a₁ b₁ h₁ ≠ pt a₂ b₂ h₂ := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ hdet heq
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff ℚ _ _ _ _).mp heq
    have h0 : (c : ℚ) * a₂ = a₁ := by simpa [Units.smul_def] using congrFun hc 0
    have h1 : (c : ℚ) * b₂ = b₁ := by simpa [Units.smul_def] using congrFun hc 1
    exact hdet (by calc a₁ * b₂ = ((c : ℚ) * a₂) * b₂ := by rw [h0]
      _ = a₂ * ((c : ℚ) * b₂) := by ring
      _ = a₂ * b₁ := by rw [h1])
  have hf0 := hf p₀; rw [hswap, Equiv.swap_apply_left p₀ p₁] at hf0
  have hf1 := hf p₁; rw [hswap, Equiv.swap_apply_right p₀ p₁] at hf1
  have hf2 := hf p₂; rw [hswap, Equiv.swap_apply_of_ne_of_ne
    (hp_ne 1 1 1 0 (Or.inl one_ne_zero) (Or.inl one_ne_zero) (by norm_num))
    (hp_ne 1 1 0 1 (Or.inl one_ne_zero) (Or.inr one_ne_zero) (by norm_num))] at hf2
  have hf3 := hf p₃; rw [hswap, Equiv.swap_apply_of_ne_of_ne
    (hp_ne 1 2 1 0 (Or.inl one_ne_zero) (Or.inl one_ne_zero) (by norm_num))
    (hp_ne 1 2 0 1 (Or.inl one_ne_zero) (Or.inr one_ne_zero) (by norm_num))] at hf3
  simp only [p₀, p₁, p₂, p₃, pt, semilinearMapEquiv_mk] at hf0 hf1 hf2 hf3
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff ℚ _ _ _ _).mp hf0.symm
  obtain ⟨b, hb⟩ := (mk_eq_mk_iff ℚ _ _ _ _).mp hf1.symm
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff ℚ _ _ _ _).mp hf2.symm
  obtain ⟨d, hd⟩ := (mk_eq_mk_iff ℚ _ _ _ _).mp hf3.symm
  have h11 : (![1, 1] : Fin 2 → ℚ) = ![1, 0] + ![0, 1] := by ext i; fin_cases i <;> simp
  have hf11 : f ![1, 1] = b • ![1, 0] + a • ![0, 1] := by
    rw [h11, map_add, ← ha, ← hb, add_comm]
  have hbc : (b : ℚ) = (c : ℚ) := by
    simpa [Units.smul_def] using congrFun (hf11.symm.trans hc.symm) 0
  have hac : (a : ℚ) = (c : ℚ) := by
    simpa [Units.smul_def] using congrFun (hf11.symm.trans hc.symm) 1
  have h12 : (![1, 2] : Fin 2 → ℚ) = ![1, 0] + (2 : ℚ) • ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hf12 : f ![1, 2] = (2 * (b : ℚ)) • ![1, 0] + (a : ℚ) • ![0, 1] := by
    rw [h12, map_add, f.map_smulₛₗ, map_ofNat σ 2, ← ha, ← hb, Units.smul_def, Units.smul_def,
      smul_smul, add_comm]
  have heq12 := hf12.symm.trans hd.symm
  have h0 := congrFun heq12 0
  have h1 := congrFun heq12 1
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, Units.smul_def] at h0 h1
  rw [hbc] at h0; rw [hac] at h1
  exact c.ne_zero (by linarith)

/-- Dimension-sharpness counterexample (`Fin 2 → ℚ`): `swapFinTwoRat` is a collineation on
`ℙ ℚ (Fin 2 → ℚ)` not induced by any `f : (Fin 2 → ℚ) ≃ₛₗ[σ] (Fin 2 → ℚ)`, showing that
`3 ≤ Module.rank K V` in `IsCollineation.exists_semilinearEquiv` is sharp. -/
theorem not_exists_semilinearMapEquiv_swapFinTwoRat :
    ¬ ∃ (σ : ℚ →+* ℚ) (τ : ℚ →+* ℚ) (_ : RingHomInvPair σ τ) (_ : RingHomInvPair τ σ)
      (f : (Fin 2 → ℚ) ≃ₛₗ[σ] (Fin 2 → ℚ)),
        ∀ p : ℙ ℚ (Fin 2 → ℚ), swapFinTwoRat p = semilinearMapEquiv f p := by
  rintro ⟨σ, τ, h1, h2, f, hf⟩
  exact not_exists_semilinear_of_swapFinTwoRat f hf

/-- Bundled `RingEquiv` form of the `Fin 2 → ℚ` dimension-sharpness counterexample. -/
theorem not_exists_semilinearEquiv_swapFinTwoRat :
    ¬ ∃ (σ : ℚ ≃+* ℚ) (f : (Fin 2 → ℚ) ≃ₛₗ[σ.toRingHom] (Fin 2 → ℚ)),
      swapFinTwoRat = semilinearMapEquiv f := by
  rintro ⟨σ, f, hf⟩
  exact not_exists_semilinear_of_swapFinTwoRat f (fun p ↦ Equiv.congr_fun hf p)

end Witnesses

end Projectivization
