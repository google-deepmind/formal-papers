module

public import PaperLib.LinearAlgebra.Projectivization.Collineation.Lattice

/-!
# Fundamental Theorem of Projective Geometry (Artin–Faure Construction)

Coordinate-free Artin–Faure proof of the **Fundamental Theorem of Projective Geometry** over
fields `[Field K]` and `[Field L]` with `3 ≤ Module.rank K V`: every collineation
`T : ℙ K V ≃ ℙ L W` is induced by a semilinear isomorphism `f : V ≃ₛₗ[σ.toRingHom] W` for a
field isomorphism `σ : K ≃+* L` (`Projectivization.IsCollineation.exists_semilinearEquiv` and
`Projectivization.IsCollineation.exists_semilinearEquiv_apply`).

## Main declarations

* `Projectivization.instRingHomInvPairToRingHom`,
  `Projectivization.instRingHomInvPairSymmToRingHom`:
  scoped `RingHomInvPair` instances for `RingEquiv.toRingHom` over fields.
* `Projectivization.IsCollineation.exists_semilinearEquiv`,
  `Projectivization.IsCollineation.exists_semilinearEquiv_apply`:
  every collineation `T : ℙ K V ≃ ℙ L W` (`3 ≤ Module.rank K V`) is `semilinearMapEquiv f` for
  a field isomorphism `σ : K ≃+* L` and a `σ`-semilinear equivalence `f : V ≃ₛₗ[σ.toRingHom] W`.

## References

* Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić, Svetlana Zhilina, *What does
  Birkhoff-James orthogonality know about the norm?*, arXiv:2109.09414 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

section FundamentalTheorem

variable {K L V W : Type*} [Field K] [Field L] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module L W]

private lemma mk_smul_add_mem_joinLine {R E : Type*} [DivisionRing R] [AddCommGroup E] [Module R E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (a b : R) (hab : a • u + b • v ≠ 0) :
    mk R (a • u + b • v) hab ∈ joinLine (mk R u hu) (mk R v hv) := by
  rw [← Subspace.mem_submodule_iff _ hab, submodule_joinLine, submodule_mk, submodule_mk]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self u)))
    (Submodule.mem_sup_right (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self v)))

private lemma mk_add_mem_joinLine {R E : Type*} [DivisionRing R] [AddCommGroup E] [Module R E]
    {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v + w ≠ 0) :
    mk R (v + w) hvw ∈ joinLine (mk R v hv) (mk R w hw) := by
  simpa only [one_smul] using mk_smul_add_mem_joinLine hv hw (1 : R) (1 : R)
    (by simpa only [one_smul] using hvw)

private lemma decomp_mem_sup_span {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    {x y z : E} (h : z ∈ (R ∙ x) ⊔ (R ∙ y)) :
    ∃ a b : R, a • x + b • y = z := by
  obtain ⟨v₁, hv₁, v₂, hv₂, hvz⟩ := Submodule.mem_sup.mp h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
  exact ⟨a, b, hvz⟩

private lemma existsUnique_add_mem_submodule_of_mem_joinLine
    {p q r : ℙ L W} (hr : r ∈ joinLine p q) (hrq : r ≠ q)
    {w : W} (hw : w ≠ 0) (hwp : mk L w hw = p) :
    ∃! y : W, y ∈ q.submodule ∧ w + y ∈ r.submodule := by
  let z := q.rep; let u := r.rep
  have hz : z ≠ 0 := q.rep_ne_zero; have hu : u ≠ 0 := r.rep_ne_zero
  have hu_mem : u ∈ (L ∙ w) ⊔ (L ∙ z) := by
    have hr_sub : u ∈ (joinLine p q).submodule :=
      (Subspace.mem_submodule_iff _ hu).mpr (r.mk_rep.symm ▸ hr)
    rwa [submodule_joinLine, ← hwp, submodule_mk, submodule_eq q] at hr_sub
  obtain ⟨a, b, huv⟩ := decomp_mem_sup_span hu_mem
  have ha : a ≠ 0 := by
    rintro rfl; rw [zero_smul, zero_add] at huv
    exact hrq ((r.mk_rep).symm.trans (by
      rw [← q.mk_rep, mk_eq_mk_iff_mem_span hu hz, ← huv]
      exact Submodule.smul_mem _ b (Submodule.mem_span_singleton_self z)))
  have hyr : w + (a⁻¹ * b) • z ∈ r.submodule := by
    rw [show w + (a⁻¹ * b) • z = a⁻¹ • u by
      rw [← huv, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul], submodule_eq r]
    exact Submodule.smul_mem _ a⁻¹ (Submodule.mem_span_singleton_self u)
  have hyq : (a⁻¹ * b) • z ∈ q.submodule := by
    rw [submodule_eq q]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)
  refine ⟨(a⁻¹ * b) • z, ⟨hyq, hyr⟩, fun y' ⟨hy'q, hy'r⟩ ↦ ?_⟩
  rw [submodule_eq r] at hyr hy'r
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hyr
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hy'r
  by_cases hc : c₁ = c₂
  · exact (add_left_cancel (hc₁.symm.trans (hc ▸ hc₂))).symm
  · have hsub : y' - (a⁻¹ * b) • z = (c₂ - c₁) • u := by
      rw [sub_smul, hc₂, hc₁, add_sub_add_left_eq_sub]
    have hu_q : u ∈ q.submodule := by
      rw [show u = (c₂ - c₁)⁻¹ • (y' - (a⁻¹ * b) • z) by
        rw [hsub, inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hc))]]
      exact q.submodule.smul_mem _ (q.submodule.sub_mem hy'q hyq)
    exact absurd ((r.mk_rep).symm.trans (by
      rw [← q.mk_rep, mk_eq_mk_iff_mem_span hu hz, ← submodule_eq q]; exact hu_q)) hrq

private lemma exists_notMem_span_two (hV : 3 ≤ Module.rank K V) (x y : V) :
    ∃ z : V, z ∉ (K ∙ x) ⊔ (K ∙ y) := by
  by_contra! hall
  have hsp : Submodule.span K ({x, y} : Set V) = ⊤ := by
    rw [← Set.singleton_union, Submodule.span_union, eq_top_iff]; exact fun z _ ↦ hall z
  have hle : Module.rank K V ≤ 2 := by
    rw [← rank_top, ← hsp]
    exact (rank_span_le _).trans (Cardinal.mk_insert_le.trans (by
      have h1 : Cardinal.mk ({y} : Set V) = 1 := Cardinal.mk_singleton y
      rw [h1]; exact one_add_one_eq_two.le))
  exact absurd (hV.trans hle) (by exact_mod_cast (by decide : ¬ (3 ≤ 2)))

private lemma linearIndependent_pair_of_notMem {R E : Type*} [DivisionRing R] [AddCommGroup E]
    [Module R E] {v u : E} (hv : v ≠ 0) (hu : u ∉ R ∙ v) :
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

private lemma linearIndependent_fin3_eq_zero {R E : Type*} [DivisionRing R] [AddCommGroup E]
    [Module R E] {x₀ x₁ x₂ : E} (hli : LinearIndependent R ![x₀, x₁, x₂]) {a b c : R}
    (hsum : a • x₀ + b • x₁ + c • x₂ = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h := Fintype.linearIndependent_iff.mp hli ![a, b, c]
    (by rw [Fin.sum_univ_three]; exact hsum)
  exact ⟨h 0, h 1, h 2⟩

private lemma linearIndependent_three_of_notMem {v u z : V} (hv : v ≠ 0) (hu : u ∉ K ∙ v)
    (hz : z ∉ (K ∙ v) ⊔ (K ∙ u)) : LinearIndependent K ![v, u, z] := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
  have hc2 : c 2 = 0 := by
    by_contra hc20
    have h1 : c 2 • z = -(c 0 • v + c 1 • u) := eq_neg_of_add_eq_zero_right hc
    have hzeq : z = (-(c 2)⁻¹ * c 0) • v + (-(c 2)⁻¹ * c 1) • u := by
      calc z = (c 2)⁻¹ • (c 2 • z) := (inv_smul_smul₀ hc20 z).symm
      _ = (c 2)⁻¹ • (-(c 0 • v + c 1 • u)) := by rw [h1]
      _ = (-(c 2)⁻¹ * c 0) • v + (-(c 2)⁻¹ * c 1) • u := by
        simp only [smul_neg, smul_add, smul_smul, neg_mul, neg_smul]
        rw [neg_add_rev, add_comm]
    exact hz (hzeq ▸ Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))))
  rw [hc2, zero_smul, add_zero] at hc
  have h01 := Fintype.linearIndependent_iff.mp (linearIndependent_pair_of_notMem hv hu)
    ![c 0, c 1] (by rw [Fin.sum_univ_two]; exact hc)
  intro i; fin_cases i <;> [exact h01 0; exact h01 1; exact hc2]

private lemma linearIndependent_of_independent_vec {R E : Type*} [DivisionRing R] [AddCommGroup E]
    [Module R E] {ι : Type*} {p : ι → ℙ R E} (hp : Independent p) {w : ι → E}
    (hw : ∀ i, w i ≠ 0) (hmk : ∀ i, mk R (w i) (hw i) = p i) :
    LinearIndependent R w := by
  choose a ha using fun i ↦ exists_smul_eq_mk_rep R (w i) (hw i)
  have hrep : (Projectivization.rep ∘ p) = fun i ↦ (a i : R) • w i := by
    ext i; rw [Function.comp_apply, ← hmk i, ← ha i, Units.smul_def]
  have hli := independent_iff.mp hp
  rw [hrep] at hli
  convert hli.units_smul a⁻¹ using 1
  ext i; simp [← Units.smul_def]

private lemma add_smul_ne_zero_of_notMem {v u : V} (hu : u ∉ K ∙ v) (a : K) :
    a • v + u ≠ 0 := fun h ↦ hu <| by
  rw [show u = (-a) • v by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

private lemma add_smul_notMem_of_notMem {v u : V} (hu : u ∉ K ∙ v) (a : K) :
    a • v + u ∉ K ∙ v := fun h ↦ hu <| by
  rw [show u = (a • v + u) - a • v from (add_sub_cancel_left _ _).symm]
  exact Submodule.sub_mem _ h (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v))

private noncomputable def faureW₀ (T : ℙ K V ≃ ℙ L W) {e₀ : V} (he₀ : e₀ ≠ 0) : W :=
  (T (mk K e₀ he₀)).rep

private lemma faureW₀_ne_zero (T : ℙ K V ≃ ℙ L W) {e₀ : V} (he₀ : e₀ ≠ 0) :
    faureW₀ T he₀ ≠ 0 :=
  (T (mk K e₀ he₀)).rep_ne_zero

private lemma mk_faureW₀ (T : ℙ K V ≃ ℙ L W) {e₀ : V} (he₀ : e₀ ≠ 0) :
    mk L (faureW₀ T he₀) (faureW₀_ne_zero T he₀) = T (mk K e₀ he₀) :=
  (T (mk K e₀ he₀)).mk_rep

private lemma faureAux_hyp (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T)
    {e₀ : V} (he₀ : e₀ ≠ 0) {v : V} (hv : v ∉ K ∙ e₀) :
    let hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Submodule.zero_mem _)
    let hev0 : e₀ + v ≠ 0 := by simpa only [one_smul] using add_smul_ne_zero_of_notMem hv 1
    T (mk K (e₀ + v) hev0) ∈ joinLine (T (mk K e₀ he₀)) (T (mk K v hv0)) ∧
      T (mk K (e₀ + v) hev0) ≠ T (mk K v hv0) := by
  intro hv0 hev0
  refine ⟨(hT _ _ _).mp (mk_add_mem_joinLine he₀ hv0 hev0), fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((mk_eq_mk_iff_mem_span hev0 hv0).mp
    (T.injective h))
  have hc1 : c ≠ 1 := by
    rintro rfl; rw [one_smul] at hc
    exact he₀ (by rw [← add_sub_cancel_right e₀ v, ← hc, sub_self])
  exact hv (by
    rw [show v = (c - 1)⁻¹ • e₀ from by
      rw [show e₀ = (c - 1) • v from by rw [sub_smul, one_smul, hc]; simp,
        inv_smul_smul₀ (sub_ne_zero.mpr hc1)]]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₀))

private noncomputable def faureAux (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T)
    {e₀ : V} (he₀ : e₀ ≠ 0) (v : V) : W := by
  classical exact
    if hv : v ∈ K ∙ e₀ then 0
    else
      let hyp := faureAux_hyp T hT he₀ hv
      Classical.choose (existsUnique_add_mem_submodule_of_mem_joinLine hyp.1 hyp.2
        (faureW₀_ne_zero T he₀) (mk_faureW₀ T he₀)).exists

private lemma faureAux_spec (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T)
    {e₀ : V} (he₀ : e₀ ≠ 0) {v : V} (hv : v ∉ K ∙ e₀) (hv0 : v ≠ 0) (hev0 : e₀ + v ≠ 0) :
    faureAux T hT he₀ v ∈ (T (mk K v hv0)).submodule ∧
      faureW₀ T he₀ + faureAux T hT he₀ v ∈ (T (mk K (e₀ + v) hev0)).submodule := by
  classical
  let hyp := faureAux_hyp T hT he₀ hv
  simpa only [faureAux, hv, ↓reduceDIte] using Classical.choose_spec
    (existsUnique_add_mem_submodule_of_mem_joinLine hyp.1 hyp.2
      (faureW₀_ne_zero T he₀) (mk_faureW₀ T he₀)).exists

private lemma faureAux_ne_zero (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T)
    {e₀ : V} (he₀ : e₀ ≠ 0) {v : V} (hv : v ∉ K ∙ e₀) :
    faureAux T hT he₀ v ≠ 0 := by
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Submodule.zero_mem _)
  have hev0 : e₀ + v ≠ 0 := by simpa only [one_smul] using add_smul_ne_zero_of_notMem hv 1
  have hsp := (faureAux_spec T hT he₀ hv hv0 hev0).2
  intro hz; rw [hz, add_zero] at hsp
  have heq : T (mk K e₀ he₀) = T (mk K (e₀ + v) hev0) := by
    rw [← mk_faureW₀ T he₀, ← (T (mk K (e₀ + v) hev0)).mk_rep,
      mk_eq_mk_iff_mem_span (faureW₀_ne_zero T he₀) (rep_ne_zero _), ← submodule_eq]
    exact hsp
  have hmem := (mk_eq_mk_iff_mem_span hev0 he₀).mp (T.injective heq).symm
  exact hv (by
    rw [show v = (e₀ + v) - e₀ from (add_sub_cancel_left e₀ v).symm]
    exact Submodule.sub_mem _ hmem (Submodule.mem_span_singleton_self e₀))

private lemma mk_faureAux (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T)
    {e₀ : V} (he₀ : e₀ ≠ 0) {v : V} (hv : v ∉ K ∙ e₀) (hv0 : v ≠ 0) :
    mk L (faureAux T hT he₀ v) (faureAux_ne_zero T hT he₀ hv) = T (mk K v hv0) := by
  have hev0 : e₀ + v ≠ 0 := by simpa only [one_smul] using add_smul_ne_zero_of_notMem hv 1
  have hmem := (faureAux_spec T hT he₀ hv hv0 hev0).1
  rw [← (T (mk K v hv0)).mk_rep, mk_eq_mk_iff_mem_span _ (rep_ne_zero _), ← submodule_eq]
  exact hmem

private lemma mk_add_faureAux (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T)
    {e₀ : V} (he₀ : e₀ ≠ 0) {v : V} (hv : v ∉ K ∙ e₀) (hev0 : e₀ + v ≠ 0) :
    faureW₀ T he₀ + faureAux T hT he₀ v ≠ 0 ∧
      ∀ hne, mk L (faureW₀ T he₀ + faureAux T hT he₀ v) hne = T (mk K (e₀ + v) hev0) := by
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Submodule.zero_mem _)
  have hmem := (faureAux_spec T hT he₀ hv hv0 hev0).2
  have hne : faureW₀ T he₀ + faureAux T hT he₀ v ≠ 0 := fun hz ↦ by
    have heq : T (mk K v hv0) = T (mk K e₀ he₀) := by
      rw [← mk_faureAux T hT he₀ hv hv0, ← mk_faureW₀ T he₀,
        mk_eq_mk_iff_mem_span _ (faureW₀_ne_zero T he₀), eq_neg_of_add_eq_zero_right hz]
      exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
    exact hv ((mk_eq_mk_iff_mem_span hv0 he₀).mp (T.injective heq))
  refine ⟨hne, fun hne' ↦ ?_⟩
  rw [← (T (mk K (e₀ + v) hev0)).mk_rep, mk_eq_mk_iff_mem_span hne' (rep_ne_zero _),
    ← submodule_eq]
  exact hmem

private lemma eq_faureAux (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T)
    {e₀ : V} (he₀ : e₀ ≠ 0) {v : V} (hv : v ∉ K ∙ e₀) (hv0 : v ≠ 0) (hev0 : e₀ + v ≠ 0)
    {y : W} (hy1 : y ∈ (T (mk K v hv0)).submodule)
    (hy2 : faureW₀ T he₀ + y ∈ (T (mk K (e₀ + v) hev0)).submodule) :
    y = faureAux T hT he₀ v := by
  have hyp := faureAux_hyp T hT he₀ hv
  exact (existsUnique_add_mem_submodule_of_mem_joinLine hyp.1 hyp.2
    (faureW₀_ne_zero T he₀) (mk_faureW₀ T he₀)).unique
    ⟨hy1, hy2⟩ (faureAux_spec T hT he₀ hv hv0 hev0)

private lemma notMem_of_linearIndependent_fin3 {e₀ u v : V}
    (hli : LinearIndependent K ![e₀, u, v]) (a b c : K) (hb : b ≠ 0 ∨ c ≠ 0) :
    a • e₀ + b • u + c • v ∉ K ∙ e₀ := by
  intro h
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp h
  have hz := linearIndependent_fin3_eq_zero hli
    (show (a - k) • e₀ + b • u + c • v = 0 by rw [sub_smul, hk]; abel)
  exact hb.elim (fun h ↦ h hz.2.1) (fun h ↦ h hz.2.2)

private lemma linearIndependent_faureAux_three (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T)
    {e₀ : V} (he₀ : e₀ ≠ 0) {u v : V} (hli : LinearIndependent K ![e₀, u, v]) :
    LinearIndependent L ![faureW₀ T he₀, faureAux T hT he₀ u, faureAux T hT he₀ v] := by
  have hu0 : u ≠ 0 := hli.ne_zero 1; have hv0 : v ≠ 0 := hli.ne_zero 2
  have hu : u ∉ K ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 1 0 (Or.inl one_ne_zero)
  have hv : v ∉ K ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 0 1 (Or.inr one_ne_zero)
  have hIp : Independent ![mk K e₀ he₀, mk K u hu0, mk K v hv0] := by
    convert Independent.mk ![e₀, u, v] (fun i ↦ by fin_cases i <;> assumption) hli using 1
    ext i; fin_cases i <;> rfl
  exact linearIndependent_of_independent_vec ((hT.independent_fin_three_iff _ _ _).mpr hIp)
    (fun i ↦ by fin_cases i <;> [exact faureW₀_ne_zero T he₀;
      exact faureAux_ne_zero T hT he₀ hu; exact faureAux_ne_zero T hT he₀ hv])
    (fun i ↦ by fin_cases i <;> [exact mk_faureW₀ T he₀;
      exact mk_faureAux T hT he₀ hu hu0; exact mk_faureAux T hT he₀ hv hv0])

private lemma faureAux_add_of_indep (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T)
    {e₀ : V} (he₀ : e₀ ≠ 0) {u v : V} (hli : LinearIndependent K ![e₀, u, v]) :
    faureAux T hT he₀ (u + v) = faureAux T hT he₀ u + faureAux T hT he₀ v := by
  let f₀ := faureAux T hT he₀; let w₀ := faureW₀ T he₀
  have hu0 : u ≠ 0 := hli.ne_zero 1; have hv0 : v ≠ 0 := hli.ne_zero 2
  have hu : u ∉ K ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 1 0 (Or.inl one_ne_zero)
  have hv : v ∉ K ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 0 1 (Or.inr one_ne_zero)
  have huv : u + v ∉ K ∙ e₀ := by
    simpa using notMem_of_linearIndependent_fin3 hli 0 1 1 (Or.inl one_ne_zero)
  have huv0 : u + v ≠ 0 := fun h ↦ huv (h ▸ Submodule.zero_mem _)
  have heu0 : e₀ + u ≠ 0 := by simpa only [one_smul] using add_smul_ne_zero_of_notMem hu 1
  have hev0 : e₀ + v ≠ 0 := by simpa only [one_smul] using add_smul_ne_zero_of_notMem hv 1
  have heuv0 : e₀ + (u + v) ≠ 0 := by simpa only [one_smul] using add_smul_ne_zero_of_notMem huv 1
  have hWli := linearIndependent_faureAux_three T hT he₀ hli
  have hwf0u := mk_add_faureAux T hT he₀ hu heu0
  have hwf0v := mk_add_faureAux T hT he₀ hv hev0
  have hf0u := mk_faureAux T hT he₀ hu hu0
  have hf0v := mk_faureAux T hT he₀ hv hv0
  have hstep1 : w₀ + (f₀ u + f₀ v) ∈ (T (mk K (e₀ + (u + v)) heuv0)).submodule := by
    let z := (T (mk K (e₀ + (u + v)) heuv0)).rep
    have hz : z ≠ 0 := (T (mk K (e₀ + (u + v)) heuv0)).rep_ne_zero
    have hz1 : z ∈ (L ∙ (w₀ + f₀ u)) ⊔ (L ∙ f₀ v) := by
      have hm_pre : mk K (e₀ + (u + v)) heuv0 ∈ joinLine (mk K (e₀ + u) heu0) (mk K v hv0) := by
        convert mk_add_mem_joinLine heu0 hv0 (by rwa [add_assoc]) using 2
        exact (add_assoc _ _ _).symm
      have hm := (hT _ _ _).mp hm_pre
      have hsub := (Subspace.mem_submodule_iff _ hz).mpr
        ((T (mk K (e₀ + (u + v)) heuv0)).mk_rep.symm ▸ hm)
      rwa [submodule_joinLine, ← hwf0u.2 hwf0u.1, ← hf0v, submodule_mk, submodule_mk] at hsub
    have hz2 : z ∈ (L ∙ (w₀ + f₀ v)) ⊔ (L ∙ f₀ u) := by
      have heq : (e₀ + v) + u = e₀ + (u + v) := by abel
      have hm_pre : mk K (e₀ + (u + v)) heuv0 ∈ joinLine (mk K (e₀ + v) hev0) (mk K u hu0) := by
        convert mk_add_mem_joinLine hev0 hu0 (heq.symm ▸ heuv0) using 2; exact heq.symm
      have hm := (hT _ _ _).mp hm_pre
      have hsub := (Subspace.mem_submodule_iff _ hz).mpr
        ((T (mk K (e₀ + (u + v)) heuv0)).mk_rep.symm ▸ hm)
      rwa [submodule_joinLine, ← hwf0v.2 hwf0v.1, ← hf0u, submodule_mk, submodule_mk] at hsub
    obtain ⟨a₁, b₁, hz_eq1⟩ := decomp_mem_sup_span hz1
    obtain ⟨a₂, b₂, hz_eq2⟩ := decomp_mem_sup_span hz2
    have hdiff : (a₁ - a₂) • w₀ + (a₁ - b₂) • f₀ u + (b₁ - a₂) • f₀ v = 0 := by
      calc (a₁ - a₂) • w₀ + (a₁ - b₂) • f₀ u + (b₁ - a₂) • f₀ v
        _ = (a₁ • (w₀ + f₀ u) + b₁ • f₀ v) - (a₂ • (w₀ + f₀ v) + b₂ • f₀ u) := by
            simp only [sub_smul, smul_add]; abel
        _ = 0 := by rw [hz_eq1, hz_eq2, sub_self]
    obtain ⟨ha12, _, hb1a2⟩ := linearIndependent_fin3_eq_zero hWli hdiff
    have ha1_eq_b1 : a₁ = b₁ := (sub_eq_zero.mp ha12).trans (sub_eq_zero.mp hb1a2).symm
    have ha1_ne : a₁ ≠ 0 := by
      rintro rfl; rw [← ha1_eq_b1, zero_smul, zero_smul, add_zero] at hz_eq1; exact hz hz_eq1.symm
    rw [show w₀ + (f₀ u + f₀ v) = a₁⁻¹ • z by
      rw [← hz_eq1, ← ha1_eq_b1, ← smul_add, ← add_assoc, inv_smul_smul₀ ha1_ne], submodule_eq]
    exact Submodule.smul_mem _ a₁⁻¹ (Submodule.mem_span_singleton_self z)
  have hstep2 : f₀ u + f₀ v ∈ (T (mk K (u + v) huv0)).submodule := by
    let y := (T (mk K (u + v) huv0)).rep
    have hy : y ≠ 0 := (T (mk K (u + v) huv0)).rep_ne_zero
    have hy1 : y ∈ (L ∙ f₀ u) ⊔ (L ∙ f₀ v) := by
      have hm := (hT _ _ _).mp (mk_add_mem_joinLine hu0 hv0 huv0)
      have hsub := (Subspace.mem_submodule_iff _ hy).mpr
        ((T (mk K (u + v) huv0)).mk_rep.symm ▸ hm)
      rwa [submodule_joinLine, ← hf0u, ← hf0v, submodule_mk, submodule_mk] at hsub
    have hy2 : y ∈ (L ∙ w₀) ⊔ (L ∙ (w₀ + (f₀ u + f₀ v))) := by
      have heq : (-1 : K) • e₀ + (1 : K) • (e₀ + (u + v)) = u + v := by
        rw [neg_one_smul, one_smul]; abel
      have hm_pre : mk K (u + v) huv0 ∈ joinLine (mk K e₀ he₀) (mk K (e₀ + (u + v)) heuv0) := by
        convert mk_smul_add_mem_joinLine he₀ heuv0 (-1 : K) 1 (heq.symm ▸ huv0) using 2
        exact heq.symm
      have hm := (hT _ _ _).mp hm_pre
      have hw0uv : w₀ + (f₀ u + f₀ v) ≠ 0 := fun h0 ↦ one_ne_zero
        (linearIndependent_fin3_eq_zero hWli (by
          rw [one_smul, one_smul, one_smul, add_assoc]; exact h0)).1
      have hsub_euv : (T (mk K (e₀ + (u + v)) heuv0)).submodule = L ∙ (w₀ + (f₀ u + f₀ v)) := by
        rw [← submodule_mk _ hw0uv]; congr 1; symm
        exact ((mk_eq_mk_iff_mem_span hw0uv (rep_ne_zero _)).mpr
          (by rw [← submodule_eq]; exact hstep1)).trans (T (mk K (e₀ + (u + v)) heuv0)).mk_rep
      have hsub := (Subspace.mem_submodule_iff _ hy).mpr
        ((T (mk K (u + v) huv0)).mk_rep.symm ▸ hm)
      rwa [submodule_joinLine, ← mk_faureW₀ T he₀, submodule_mk, hsub_euv] at hsub
    obtain ⟨d₁, d₂, hy_eq1⟩ := decomp_mem_sup_span hy1
    obtain ⟨c₁, c₂, hy_eq2⟩ := decomp_mem_sup_span hy2
    have hdiff : (c₁ + c₂) • w₀ + (c₂ - d₁) • f₀ u + (c₂ - d₂) • f₀ v = 0 := by
      calc (c₁ + c₂) • w₀ + (c₂ - d₁) • f₀ u + (c₂ - d₂) • f₀ v
        _ = (c₁ • w₀ + c₂ • (w₀ + (f₀ u + f₀ v))) - (d₁ • f₀ u + d₂ • f₀ v) := by
            simp only [add_smul, sub_smul, smul_add]; abel
        _ = 0 := sub_eq_zero.mpr (hy_eq2.trans hy_eq1.symm)
    obtain ⟨_, hc2d1, hc2d2⟩ := linearIndependent_fin3_eq_zero hWli hdiff
    have hd1 : d₁ = c₂ := (sub_eq_zero.mp hc2d1).symm
    have hd2 : d₂ = c₂ := (sub_eq_zero.mp hc2d2).symm
    have hc2_ne : c₂ ≠ 0 := by
      rintro rfl; rw [hd1, hd2, zero_smul, zero_smul, add_zero] at hy_eq1; exact hy hy_eq1.symm
    rw [show f₀ u + f₀ v = c₂⁻¹ • y by
      rw [← hy_eq1, hd1, hd2, ← smul_add, inv_smul_smul₀ hc2_ne], submodule_eq]
    exact Submodule.smul_mem _ c₂⁻¹ (Submodule.mem_span_singleton_self y)
  exact (eq_faureAux T hT he₀ huv huv0 heuv0 hstep2 hstep1).symm

private lemma faureAux_neg (hV : 3 ≤ Module.rank K V) (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T)
    {e₀ : V} (he₀ : e₀ ≠ 0) {z : V} (hz : z ∉ K ∙ e₀) :
    faureAux T hT he₀ (-z) = -faureAux T hT he₀ z := by
  obtain ⟨x, hx⟩ := exists_notMem_span_two hV e₀ z
  have hli1 : LinearIndependent K ![e₀, x, z] := by
    refine linearIndependent_three_of_notMem he₀ (fun h ↦ hx (Submodule.mem_sup_left h))
      fun hmem ↦ ?_
    obtain ⟨v₁, hv₁, v₂, hv₂, hxv⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    have hc : c ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at hxv; exact hz (hxv ▸ hv₁)
    have hxz : x = (-c⁻¹) • v₁ + c⁻¹ • z := by
      calc x = c⁻¹ • (c • x) := (inv_smul_smul₀ hc x).symm
      _ = c⁻¹ • (z - v₁) := by rw [← hxv, add_sub_cancel_left]
      _ = (-c⁻¹) • v₁ + c⁻¹ • z := by rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm]
    exact hx (hxz ▸ Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ hv₁))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z))))
  have hli2 : LinearIndependent K ![e₀, x + z, -z] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
    have hc' : c 0 • e₀ + c 1 • x + (c 1 - c 2) • z = 0 := by
      calc c 0 • e₀ + c 1 • x + (c 1 - c 2) • z
        _ = c 0 • e₀ + c 1 • (x + z) + c 2 • (-z) := by
            simp only [smul_add, sub_smul, smul_neg]; abel
        _ = 0 := hc
    obtain ⟨h0, h1, h12⟩ := linearIndependent_fin3_eq_zero hli1 hc'
    intro i
    fin_cases i <;> [exact h0; exact h1; exact neg_eq_zero.mp (by rwa [h1, zero_sub] at h12)]
  have hadd1 := faureAux_add_of_indep T hT he₀ hli1
  have hadd2 := faureAux_add_of_indep T hT he₀ hli2
  rw [add_neg_cancel_right, hadd1] at hadd2
  exact eq_neg_of_add_eq_zero_right (add_left_cancel (by
    simpa only [add_zero, add_assoc] using hadd2.symm))

private lemma faureAux_add_of_notMem (hV : 3 ≤ Module.rank K V)
    (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T) {e₀ : V} (he₀ : e₀ ≠ 0)
    {u v : V} (hu : u ∉ K ∙ e₀) (hv : v ∉ K ∙ e₀) (huv : u + v ∉ K ∙ e₀) :
    faureAux T hT he₀ (u + v) = faureAux T hT he₀ u + faureAux T hT he₀ v := by
  by_cases hvu : v ∈ (K ∙ e₀) ⊔ (K ∙ u)
  · obtain ⟨z, hz⟩ := exists_notMem_span_two hV e₀ u
    have hli1 : LinearIndependent K ![e₀, u, z] := linearIndependent_three_of_notMem he₀ hu hz
    have hli2 : LinearIndependent K ![e₀, v, -z] :=
      linearIndependent_three_of_notMem he₀ hv fun hmem ↦ hz <|
        (sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvu)))
          (by simpa only [neg_neg] using Submodule.neg_mem _ hmem)
    have hli3 : LinearIndependent K ![e₀, u + z, v - z] := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
      have hc12 : c 1 = c 2 := by
        by_contra hne
        have hz_mem : (c 1 - c 2) • z = -(c 0 • e₀ + c 1 • u + c 2 • v) := by
          change c 0 • e₀ + c 1 • (u + z) + c 2 • (v - z) = 0 at hc
          calc (c 1 - c 2) • z
            _ = c 0 • e₀ + c 1 • (u + z) + c 2 • (v - z) - (c 0 • e₀ + c 1 • u + c 2 • v) := by
                simp only [sub_smul, smul_add, smul_sub]; abel
            _ = -(c 0 • e₀ + c 1 • u + c 2 • v) := by rw [hc, zero_sub]
        refine hz (by
          rw [show z = (c 1 - c 2)⁻¹ • (-(c 0 • e₀ + c 1 • u + c 2 • v)) by
            rw [← hz_mem, inv_smul_smul₀ (sub_ne_zero.mpr hne)]]
          exact Submodule.smul_mem _ _ <| Submodule.neg_mem _ <| Submodule.add_mem _
            (Submodule.add_mem _
              (Submodule.mem_sup_left
                (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₀)))
              (Submodule.mem_sup_right
                (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))))
            ((K ∙ e₀ ⊔ K ∙ u).smul_mem _ hvu))
      rw [hc12] at hc
      have h02 := Fintype.linearIndependent_iff.mp (linearIndependent_pair_of_notMem he₀ huv)
        ![c 0, c 2] (by rw [Fin.sum_univ_two]; calc c 0 • e₀ + c 2 • (u + v)
          _ = c 0 • e₀ + c 2 • (u + z) + c 2 • (v - z) := by simp only [smul_add, smul_sub]; abel
          _ = 0 := hc)
      intro i; fin_cases i <;> [exact h02 0; exact hc12.trans (h02 1); exact h02 1]
    have hadd1 := faureAux_add_of_indep T hT he₀ hli1
    have hadd2 := faureAux_add_of_indep T hT he₀ hli2
    have hadd3 := faureAux_add_of_indep T hT he₀ hli3
    have hneg := faureAux_neg hV T hT he₀ (fun h ↦ hz (Submodule.mem_sup_left h))
    rw [show (u + z) + (v - z) = u + v by abel, hadd1, sub_eq_add_neg v z, hadd2, hneg] at hadd3
    calc faureAux T hT he₀ (u + v)
      _ = faureAux T hT he₀ u + faureAux T hT he₀ z +
            (faureAux T hT he₀ v + -faureAux T hT he₀ z) := hadd3
      _ = faureAux T hT he₀ u + faureAux T hT he₀ v := by abel
  · exact faureAux_add_of_indep T hT he₀ (linearIndependent_three_of_notMem he₀ hu hvu)

private lemma faureAux_add_e₀ (hV : 3 ≤ Module.rank K V)
    (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T) {e₀ : V} (he₀ : e₀ ≠ 0)
    {v : V} (hv : v ∉ K ∙ e₀) :
    faureAux T hT he₀ (e₀ + v) - faureAux T hT he₀ v = faureW₀ T he₀ := by
  let f₀ := faureAux T hT he₀; let w₀ := faureW₀ T he₀
  obtain ⟨z, hz⟩ := exists_notMem_span_two hV e₀ v
  have hz_not : z ∉ K ∙ e₀ := fun h ↦ hz (Submodule.mem_sup_left h)
  have hev_not : e₀ + v ∉ K ∙ e₀ := by simpa only [one_smul] using add_smul_notMem_of_notMem hv 1
  have hez_not : e₀ + z ∉ K ∙ e₀ := by
    simpa only [one_smul] using add_smul_notMem_of_notMem hz_not 1
  have hevz_not : (e₀ + v) + z ∉ K ∙ e₀ := fun h ↦ hz <| by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    rw [show z = (c - 1) • e₀ + (-1 : K) • v by
      rw [sub_smul, one_smul, neg_one_smul, hc]; abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self e₀)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
  have hsub_eq : f₀ (e₀ + v) - f₀ v = f₀ (e₀ + z) - f₀ z := by
    have h1 := faureAux_add_of_notMem hV T hT he₀ hev_not hz_not hevz_not
    have h2 := faureAux_add_of_notMem hV T hT he₀ hez_not hv
      (by simpa only [add_right_comm] using hevz_not)
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← h1, ← h2, add_right_comm])
  have hWli := linearIndependent_faureAux_three T hT he₀
    (linearIndependent_three_of_notMem he₀ hv hz)
  have hev0 : e₀ + v ≠ 0 := by simpa only [one_smul] using add_smul_ne_zero_of_notMem hv 1
  have hez0 : e₀ + z ≠ 0 := by simpa only [one_smul] using add_smul_ne_zero_of_notMem hz_not 1
  have heev0 : e₀ + (e₀ + v) ≠ 0 := by
    simpa only [one_smul] using add_smul_ne_zero_of_notMem hev_not 1
  have heez0 : e₀ + (e₀ + z) ≠ 0 := by
    simpa only [one_smul] using add_smul_ne_zero_of_notMem hez_not 1
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp <| by
    have hf0 := (faureAux_spec T hT he₀ hev_not hev0 heev0).1
    have hwf := mk_add_faureAux T hT he₀ hv hev0
    rwa [← hwf.2 hwf.1, submodule_mk] at hf0
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp <| by
    have hf0 := (faureAux_spec T hT he₀ hez_not hez0 heez0).1
    have hwf := mk_add_faureAux T hT he₀ hz_not hez0
    rwa [← hwf.2 hwf.1, submodule_mk] at hf0
  have hdiff : (s - t) • w₀ + (s - 1) • f₀ v + (-(t - 1)) • f₀ z = 0 := by
    calc (s - t) • w₀ + (s - 1) • f₀ v + (-(t - 1)) • f₀ z
      _ = (s • (w₀ + f₀ v) - f₀ v) - (t • (w₀ + f₀ z) - f₀ z) := by
          simp only [sub_smul, smul_add, neg_smul, one_smul]; abel
      _ = (f₀ (e₀ + v) - f₀ v) - (f₀ (e₀ + z) - f₀ z) := by rw [hs, ht]
      _ = 0 := sub_eq_zero.mpr hsub_eq
  have hs_eq : s = 1 := sub_eq_zero.mp (linearIndependent_fin3_eq_zero hWli hdiff).2.1
  rw [← hs, hs_eq, one_smul, add_sub_cancel_right]

private lemma faureAux_add_smul_e₀_sub_eq (hV : 3 ≤ Module.rank K V)
    (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T) {e₀ : V} (he₀ : e₀ ≠ 0)
    (a : K) {u v : V} (hu : u ∉ K ∙ e₀) (hv : v ∉ K ∙ e₀) :
    faureAux T hT he₀ (a • e₀ + u) - faureAux T hT he₀ u =
      faureAux T hT he₀ (a • e₀ + v) - faureAux T hT he₀ v := by
  let f₀ := faureAux T hT he₀
  have hstep : ∀ (x y : V), x ∉ K ∙ e₀ → y ∉ K ∙ e₀ → x + y ∉ K ∙ e₀ →
      f₀ (a • e₀ + x) - f₀ x = f₀ (a • e₀ + y) - f₀ y := fun x y hx hy hxy ↦ by
    have haxy : a • e₀ + (x + y) ∉ K ∙ e₀ := add_smul_notMem_of_notMem hxy a
    have h1 := faureAux_add_of_notMem hV T hT he₀ (add_smul_notMem_of_notMem hx a) hy
      (by simpa only [add_assoc] using haxy)
    have h2 := faureAux_add_of_notMem hV T hT he₀ (add_smul_notMem_of_notMem hy a) hx
      (by simpa only [add_assoc, add_comm y x] using haxy)
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← h1, ← h2, add_assoc, add_assoc, add_comm y x])
  by_cases huv : u + v ∉ K ∙ e₀
  · exact hstep u v hu hv huv
  · push Not at huv
    obtain ⟨z, hz⟩ := exists_notMem_span_two hV e₀ u
    have hz_not : z ∉ K ∙ e₀ := fun h ↦ hz (Submodule.mem_sup_left h)
    have huz_not : u + z ∉ K ∙ e₀ := fun h ↦ hz <| by
      rw [show z = (u + z) - u from (add_sub_cancel_left u z).symm]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left h)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
    have hzv_not : z + v ∉ K ∙ e₀ := fun h ↦ hz <| by
      rw [show z = ((z + v) - (u + v)) + u by abel]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.sub_mem _ h huv))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
    exact (hstep u z hu hz_not huz_not).trans (hstep z v hz_not hv hzv_not)

private noncomputable def faureMap (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T)
    {e₀ : V} (he₀ : e₀ ≠ 0) (e₁ : V) (x : V) : W := by
  classical exact
    if hx : x ∈ K ∙ e₀ then
      let a := Classical.choose (Submodule.mem_span_singleton.mp hx)
      faureAux T hT he₀ (a • e₀ + e₁) - faureAux T hT he₀ e₁
    else faureAux T hT he₀ x

private lemma faureMap_of_notMem (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T)
    {e₀ : V} (he₀ : e₀ ≠ 0) (e₁ : V) {x : V} (hx : x ∉ K ∙ e₀) :
    faureMap T hT he₀ e₁ x = faureAux T hT he₀ x := by
  classical simp only [faureMap, hx, ↓reduceDIte]

private lemma faureMap_smul_e₀ (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T)
    {e₀ : V} (he₀ : e₀ ≠ 0) (e₁ : V) (a : K) :
    faureMap T hT he₀ e₁ (a • e₀) =
      faureAux T hT he₀ (a • e₀ + e₁) - faureAux T hT he₀ e₁ := by
  classical
  have hx : a • e₀ ∈ K ∙ e₀ := Submodule.smul_mem _ a (Submodule.mem_span_singleton_self e₀)
  have ha : Classical.choose (Submodule.mem_span_singleton.mp hx) = a :=
    smul_left_injective K he₀ (Classical.choose_spec (Submodule.mem_span_singleton.mp hx))
  simp only [faureMap, dite_eq_left hx, ha]

private lemma faureMap_e₀ (hV : 3 ≤ Module.rank K V)
    (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T) {e₀ : V} (he₀ : e₀ ≠ 0)
    {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) :
    faureMap T hT he₀ e₁ e₀ = faureW₀ T he₀ := by
  have h1 := faureMap_smul_e₀ T hT he₀ e₁ 1
  rw [one_smul] at h1
  rw [h1]
  exact faureAux_add_e₀ hV T hT he₀ he₁

private lemma faureMap_add_smul_e₀_notMem (hV : 3 ≤ Module.rank K V)
    (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T) {e₀ : V} (he₀ : e₀ ≠ 0)
    {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) (a : K) {v : V} (hv : v ∉ K ∙ e₀) :
    faureMap T hT he₀ e₁ (a • e₀ + v) =
      faureMap T hT he₀ e₁ (a • e₀) + faureMap T hT he₀ e₁ v := by
  rw [faureMap_of_notMem T hT he₀ e₁ (add_smul_notMem_of_notMem hv a),
    faureMap_of_notMem T hT he₀ e₁ hv, faureMap_smul_e₀,
    faureAux_add_smul_e₀_sub_eq hV T hT he₀ a he₁ hv]
  abel

private lemma faureMap_add (hV : 3 ≤ Module.rank K V)
    (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T) {e₀ : V} (he₀ : e₀ ≠ 0)
    {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) (x y : V) :
    faureMap T hT he₀ e₁ (x + y) = faureMap T hT he₀ e₁ x + faureMap T hT he₀ e₁ y := by
  by_cases hx : x ∈ K ∙ e₀ <;> by_cases hy : y ∈ K ∙ e₀
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [← add_smul, faureMap_smul_e₀, faureMap_smul_e₀, faureMap_smul_e₀]
    have hbe1 : b • e₀ + e₁ ∉ K ∙ e₀ := add_smul_notMem_of_notMem he₁ b
    have h1 := faureMap_add_smul_e₀_notMem hV T hT he₀ he₁ a hbe1
    rw [faureMap_of_notMem T hT he₀ e₁ (add_smul_notMem_of_notMem hbe1 a),
      faureMap_of_notMem T hT he₀ e₁ hbe1, faureMap_smul_e₀] at h1
    rw [show (a + b) • e₀ + e₁ = a • e₀ + (b • e₀ + e₁) by rw [add_smul, add_assoc], h1]; abel
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact faureMap_add_smul_e₀_notMem hV T hT he₀ he₁ a hy
  · obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [add_comm, faureMap_add_smul_e₀_notMem hV T hT he₀ he₁ b hx, add_comm]
  · by_cases hxy : x + y ∈ K ∙ e₀
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxy
      have hnegx : -x ∉ K ∙ e₀ := fun h ↦ hx (by simpa using Submodule.neg_mem _ h)
      have h1 := faureMap_add_smul_e₀_notMem hV T hT he₀ he₁ a hnegx
      rw [show a • e₀ + -x = y by rw [ha]; abel, ha] at h1
      have hneg_map : faureMap T hT he₀ e₁ (-x) = -faureMap T hT he₀ e₁ x := by
        rw [faureMap_of_notMem T hT he₀ e₁ hnegx, faureMap_of_notMem T hT he₀ e₁ hx]
        exact faureAux_neg hV T hT he₀ hx
      rw [hneg_map] at h1
      calc faureMap T hT he₀ e₁ (x + y)
        _ = faureMap T hT he₀ e₁ (x + y) + -faureMap T hT he₀ e₁ x +
              faureMap T hT he₀ e₁ x := by abel
        _ = faureMap T hT he₀ e₁ y + faureMap T hT he₀ e₁ x := by rw [← h1]
        _ = faureMap T hT he₀ e₁ x + faureMap T hT he₀ e₁ y := add_comm _ _
    · rw [faureMap_of_notMem T hT he₀ e₁ hxy, faureMap_of_notMem T hT he₀ e₁ hx,
        faureMap_of_notMem T hT he₀ e₁ hy]
      exact faureAux_add_of_notMem hV T hT he₀ hx hy hxy

private lemma faureMap_zero (hV : 3 ≤ Module.rank K V) (T : ℙ K V ≃ ℙ L W)
    (hT : IsCollineation T) {e₀ : V} (he₀ : e₀ ≠ 0) {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) :
    faureMap T hT he₀ e₁ 0 = 0 := by
  have h0 := faureMap_add hV T hT he₀ he₁ 0 0
  rw [add_zero] at h0
  exact add_right_cancel (by simpa only [zero_add] using h0.symm)

private lemma faureMap_ne_zero_and_mk (hV : 3 ≤ Module.rank K V)
    (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T) {e₀ : V} (he₀ : e₀ ≠ 0)
    {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) {v : V} (hv : v ≠ 0) :
    faureMap T hT he₀ e₁ v ≠ 0 ∧
      ∀ hfv, mk L (faureMap T hT he₀ e₁ v) hfv = T (mk K v hv) := by
  by_cases hv_mem : v ∈ K ∙ e₀
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv_mem
    have ha : a ≠ 0 := by rintro rfl; exact hv (zero_smul K e₀)
    let f₀ := faureAux T hT he₀; let w₀ := faureW₀ T he₀
    obtain ⟨e₂, he₂⟩ := exists_notMem_span_two hV e₀ e₁
    have he₂_not : e₂ ∉ K ∙ e₀ := fun h ↦ he₂ (Submodule.mem_sup_left h)
    have hWli := linearIndependent_faureAux_three T hT he₀
      (linearIndependent_three_of_notMem he₀ he₁ he₂)
    have hfe_mem : ∀ {z : V} (hz : z ∉ K ∙ e₀),
        faureMap T hT he₀ e₁ (a • e₀) ∈ (L ∙ w₀) ⊔ (L ∙ f₀ z) := fun {z} hz ↦ by
      have haz_not : a • e₀ + z ∉ K ∙ e₀ := add_smul_notMem_of_notMem hz a
      have haz0 : a • e₀ + z ≠ 0 := add_smul_ne_zero_of_notMem hz a
      have hz0 : z ≠ 0 := fun h ↦ hz (h ▸ Submodule.zero_mem _)
      have hcol : T (mk K (a • e₀ + z) haz0) ∈ joinLine (T (mk K e₀ he₀)) (T (mk K z hz0)) :=
        (hT _ _ _).mp (by
          simpa only [one_smul] using mk_smul_add_mem_joinLine he₀ hz0 a 1 (by simpa using haz0))
      have hsub_mem := (Subspace.mem_submodule_iff _
        (faureAux_ne_zero T hT he₀ haz_not)).mpr <| by
          rw [mk_faureAux T hT he₀ haz_not haz0]; exact hcol
      have hfz_sub : f₀ (a • e₀ + z) ∈ (L ∙ w₀) ⊔ (L ∙ f₀ z) := by
        rwa [submodule_joinLine, ← mk_faureW₀ T he₀, ← mk_faureAux T hT he₀ hz hz0,
          submodule_mk, submodule_mk] at hsub_mem
      rw [faureMap_smul_e₀, faureAux_add_smul_e₀_sub_eq hV T hT he₀ a he₁ hz]
      exact Submodule.sub_mem _ hfz_sub
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    obtain ⟨c₁, d₁, h1eq⟩ := decomp_mem_sup_span (hfe_mem he₁)
    obtain ⟨c₂, d₂, h2eq⟩ := decomp_mem_sup_span (hfe_mem he₂_not)
    have hdiff : (c₁ - c₂) • w₀ + d₁ • f₀ e₁ + (-d₂) • f₀ e₂ = 0 := by
      calc (c₁ - c₂) • w₀ + d₁ • f₀ e₁ + (-d₂) • f₀ e₂
        _ = (c₁ • w₀ + d₁ • f₀ e₁) - (c₂ • w₀ + d₂ • f₀ e₂) := by
            simp only [sub_smul, neg_smul]; abel
        _ = 0 := sub_eq_zero.mpr (h1eq.trans h2eq.symm)
    have hd1 := (linearIndependent_fin3_eq_zero hWli hdiff).2.1
    have hfa_eq : faureMap T hT he₀ e₁ (a • e₀) = c₁ • w₀ := by
      rw [← h1eq, hd1, zero_smul, add_zero]
    have hc1 : c₁ ≠ 0 := by
      rintro rfl; rw [zero_smul] at hfa_eq
      have heq_f : f₀ (a • e₀ + e₁) = f₀ e₁ :=
        sub_eq_zero.mp (by simpa only [faureMap_smul_e₀] using hfa_eq)
      have hae10 : a • e₀ + e₁ ≠ 0 := add_smul_ne_zero_of_notMem he₁ a
      have he10 : e₁ ≠ 0 := fun h ↦ he₁ (h ▸ Submodule.zero_mem _)
      have hmk_eq : T (mk K (a • e₀ + e₁) hae10) = T (mk K e₁ he10) := by
        rw [← mk_faureAux T hT he₀ (add_smul_notMem_of_notMem he₁ a) hae10,
          ← mk_faureAux T hT he₀ he₁ he10]
        simp only [f₀, heq_f]
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
        ((mk_eq_mk_iff_mem_span hae10 he10).mp (T.injective hmk_eq))
      have hr1 : r ≠ 1 := by
        rintro rfl; rw [one_smul] at hr
        exact hv (by rw [← add_sub_cancel_right (a • e₀) e₁, ← hr, sub_self])
      exact he₁ (by
        have h1 : (r - 1) • e₁ = a • e₀ := by
          rw [sub_smul, one_smul, hr, add_sub_cancel_right]
        rw [show e₁ = ((r - 1)⁻¹ * a) • e₀ from by
          calc e₁ = (r - 1)⁻¹ • ((r - 1) • e₁) := (inv_smul_smul₀ (sub_ne_zero.mpr hr1) e₁).symm
          _ = (r - 1)⁻¹ • (a • e₀) := by rw [h1]
          _ = ((r - 1)⁻¹ * a) • e₀ := smul_smul _ _ _]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₀))
    refine ⟨by rw [hfa_eq]; exact smul_ne_zero hc1 (faureW₀_ne_zero T he₀), fun hfv ↦ ?_⟩
    rw [show mk L (faureMap T hT he₀ e₁ (a • e₀)) hfv = mk L w₀ (faureW₀_ne_zero T he₀) by
      rw [mk_eq_mk_iff_mem_span hfv (faureW₀_ne_zero T he₀), hfa_eq]
      exact Submodule.smul_mem _ c₁ (Submodule.mem_span_singleton_self _),
      show mk K (a • e₀) hv = mk K e₀ he₀ by
        rw [mk_eq_mk_iff_mem_span hv he₀]
        exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self e₀), mk_faureW₀]
  · have hne : faureMap T hT he₀ e₁ v ≠ 0 := by
      rw [faureMap_of_notMem T hT he₀ e₁ hv_mem]; exact faureAux_ne_zero T hT he₀ hv_mem
    refine ⟨hne, fun hfv ↦ ?_⟩
    simp only [faureMap_of_notMem T hT he₀ e₁ hv_mem]; exact mk_faureAux T hT he₀ hv_mem hv

private lemma exists_smul_eq_faureMap_smul (hV : 3 ≤ Module.rank K V)
    (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T) {e₀ : V} (he₀ : e₀ ≠ 0)
    {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) {v : V} (hv : v ≠ 0) (c : K) :
    ∃ r : L, faureMap T hT he₀ e₁ (c • v) = r • faureMap T hT he₀ e₁ v := by
  by_cases hc : c = 0
  · subst hc; exact ⟨0, by rw [zero_smul, zero_smul, faureMap_zero hV T hT he₀ he₁]⟩
  · have hcv : c • v ≠ 0 := smul_ne_zero hc hv
    have hf1 := faureMap_ne_zero_and_mk hV T hT he₀ he₁ hv
    have hf2 := faureMap_ne_zero_and_mk hV T hT he₀ he₁ hcv
    have hmk_eq : mk L (faureMap T hT he₀ e₁ (c • v)) hf2.1 =
        mk L (faureMap T hT he₀ e₁ v) hf1.1 := by
      rw [hf2.2 hf2.1, hf1.2 hf1.1, show mk K (c • v) hcv = mk K v hv from
        (mk_eq_mk_iff_mem_span hcv hv).mpr (Submodule.smul_mem _ c
          (Submodule.mem_span_singleton_self v))]
    exact (Submodule.mem_span_singleton.mp ((mk_eq_mk_iff_mem_span hf2.1 hf1.1).mp hmk_eq)).imp
      fun _ hr ↦ hr.symm

private lemma faureMap_smul_scalar_indep (hV : 3 ≤ Module.rank K V)
    (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T) {e₀ : V} (he₀ : e₀ ≠ 0)
    {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) (c : K) :
    let r₀ := Classical.choose (exists_smul_eq_faureMap_smul hV T hT he₀ he₁ he₀ c)
    ∀ v : V, faureMap T hT he₀ e₁ (c • v) = r₀ • faureMap T hT he₀ e₁ v := by
  intro r₀; let f := faureMap T hT he₀ e₁
  have hr₀ : f (c • e₀) = r₀ • f e₀ :=
    Classical.choose_spec (exists_smul_eq_faureMap_smul hV T hT he₀ he₁ he₀ c)
  have hindep_eq : ∀ {u v : V} (hu : u ≠ 0) (hv : v ≠ 0), mk K u hu ≠ mk K v hv →
      ∀ (ru rv : L), f (c • u) = ru • f u → f (c • v) = rv • f v → ru = rv := by
    intro u v hu hv huv ru rv hru hrv
    have huv0 : u + v ≠ 0 := fun h ↦ huv ((mk_eq_mk_iff_mem_span hu hv).mpr <| by
      rw [show u = (-1 : K) • v by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
    obtain ⟨ruv, hruv⟩ := exists_smul_eq_faureMap_smul hV T hT he₀ he₁ huv0 c
    have hfu := faureMap_ne_zero_and_mk hV T hT he₀ he₁ hu
    have hfv := faureMap_ne_zero_and_mk hV T hT he₀ he₁ hv
    have hli : LinearIndependent L ![f u, f v] := by
      rw [← independent_mk_iff_LinearIndependent hfu.1 hfv.1, independent_pair_iff_ne,
        hfu.2 hfu.1, hfv.2 hfv.1]
      exact fun h ↦ huv (T.injective h)
    have hsum : ruv • (f u + f v) = ru • f u + rv • f v := by
      rw [← faureMap_add hV T hT he₀ he₁ u v, ← hruv, smul_add,
        faureMap_add hV T hT he₀ he₁ (c • u) (c • v)]
      exact congrArg₂ (· + ·) hru hrv
    have hcomb : (ruv - ru) • f u + (ruv - rv) • f v = 0 := by
      rw [sub_smul, sub_smul]
      calc ruv • f u - ru • f u + (ruv • f v - rv • f v)
        _ = ruv • (f u + f v) - (ru • f u + rv • f v) := by rw [smul_add]; abel
        _ = 0 := sub_eq_zero.mpr hsum
    have h0 := Fintype.linearIndependent_iff.mp hli ![ruv - ru, ruv - rv]
      (by rw [Fin.sum_univ_two]; exact hcomb)
    exact (sub_eq_zero.mp (h0 0)).symm.trans (sub_eq_zero.mp (h0 1))
  intro v
  by_cases hv : v = 0
  · subst hv; rw [smul_zero, faureMap_zero hV T hT he₀ he₁, smul_zero]
  · obtain ⟨r, hr⟩ := exists_smul_eq_faureMap_smul hV T hT he₀ he₁ hv c
    by_cases hv_mem : v ∈ K ∙ e₀
    · have he10 : e₁ ≠ 0 := fun h ↦ he₁ (h ▸ Submodule.zero_mem _)
      obtain ⟨r₁, hr₁⟩ := exists_smul_eq_faureMap_smul hV T hT he₀ he₁ he10 c
      have hne01 : mk K e₀ he₀ ≠ mk K e₁ he10 := fun h ↦
        he₁ ((mk_eq_mk_iff_mem_span he10 he₀).mp h.symm)
      have hne1v : mk K e₁ he10 ≠ mk K v hv := fun h ↦ he₁ <| by
        obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp ((mk_eq_mk_iff_mem_span he10 hv).mp h)
        exact Submodule.smul_mem _ k hv_mem
      rw [hr, (hindep_eq he10 hv hne1v r₁ r hr₁ hr).symm.trans
        (hindep_eq he₀ he10 hne01 r₀ r₁ hr₀ hr₁).symm]
    · have hne0v : mk K e₀ he₀ ≠ mk K v hv := fun h ↦
        hv_mem ((mk_eq_mk_iff_mem_span hv he₀).mp h.symm)
      rw [hr, (hindep_eq he₀ hv hne0v r₀ r hr₀ hr).symm]

private noncomputable def faureRingHom (hV : 3 ≤ Module.rank K V)
    (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T) {e₀ : V} (he₀ : e₀ ≠ 0)
    {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) : K →+* L where
  toFun c := Classical.choose (exists_smul_eq_faureMap_smul hV T hT he₀ he₁ he₀ c)
  map_one' := by
    let σ1 := Classical.choose (exists_smul_eq_faureMap_smul hV T hT he₀ he₁ he₀ 1)
    have hsm : faureMap T hT he₀ e₁ ((1 : K) • e₀) = σ1 • faureMap T hT he₀ e₁ e₀ :=
      faureMap_smul_scalar_indep hV T hT he₀ he₁ 1 e₀
    rw [one_smul, faureMap_e₀ hV T hT he₀ he₁] at hsm
    exact smul_left_injective L (faureW₀_ne_zero T he₀) (hsm.symm.trans (one_smul L _).symm)
  map_mul' a b := by
    let σ := fun c ↦ Classical.choose (exists_smul_eq_faureMap_smul hV T hT he₀ he₁ he₀ c)
    let f := faureMap T hT he₀ e₁
    have h1 : f ((a * b) • e₀) = σ (a * b) • f e₀ :=
      faureMap_smul_scalar_indep hV T hT he₀ he₁ (a * b) e₀
    have h2 : f (a • (b • e₀)) = σ a • f (b • e₀) :=
      faureMap_smul_scalar_indep hV T hT he₀ he₁ a (b • e₀)
    have h3 : f (b • e₀) = σ b • f e₀ :=
      faureMap_smul_scalar_indep hV T hT he₀ he₁ b e₀
    have hfe₀ : f e₀ = faureW₀ T he₀ := faureMap_e₀ hV T hT he₀ he₁
    rw [mul_smul, h2, h3, smul_smul, hfe₀] at h1
    exact smul_left_injective L (faureW₀_ne_zero T he₀) h1.symm
  map_zero' := by
    let σ0 := Classical.choose (exists_smul_eq_faureMap_smul hV T hT he₀ he₁ he₀ 0)
    have hsm : faureMap T hT he₀ e₁ ((0 : K) • e₀) = σ0 • faureMap T hT he₀ e₁ e₀ :=
      faureMap_smul_scalar_indep hV T hT he₀ he₁ 0 e₀
    rw [zero_smul, faureMap_zero hV T hT he₀ he₁, faureMap_e₀ hV T hT he₀ he₁] at hsm
    exact smul_left_injective L (faureW₀_ne_zero T he₀) (hsm.symm.trans (zero_smul L _).symm)
  map_add' a b := by
    let σ := fun c ↦ Classical.choose (exists_smul_eq_faureMap_smul hV T hT he₀ he₁ he₀ c)
    let f := faureMap T hT he₀ e₁
    have h1 : f ((a + b) • e₀) = σ (a + b) • f e₀ :=
      faureMap_smul_scalar_indep hV T hT he₀ he₁ (a + b) e₀
    have h2 : f (a • e₀) = σ a • f e₀ := faureMap_smul_scalar_indep hV T hT he₀ he₁ a e₀
    have h3 : f (b • e₀) = σ b • f e₀ := faureMap_smul_scalar_indep hV T hT he₀ he₁ b e₀
    have hadd : f (a • e₀ + b • e₀) = f (a • e₀) + f (b • e₀) :=
      faureMap_add hV T hT he₀ he₁ (a • e₀) (b • e₀)
    have hfe₀ : f e₀ = faureW₀ T he₀ := faureMap_e₀ hV T hT he₀ he₁
    rw [add_smul, hadd, h2, h3, ← add_smul, hfe₀] at h1
    exact smul_left_injective L (faureW₀_ne_zero T he₀) h1.symm

private lemma faureRingHom_surjective (hV : 3 ≤ Module.rank K V)
    (T : ℙ K V ≃ ℙ L W) (hT : IsCollineation T) {e₀ : V} (he₀ : e₀ ≠ 0)
    {e₁ : V} (he₁ : e₁ ∉ K ∙ e₀) :
    Function.Surjective (faureRingHom hV T hT he₀ he₁) := by
  let σ := faureRingHom hV T hT he₀ he₁; let f := faureMap T hT he₀ e₁
  intro d
  by_cases hd : d = 0
  · exact ⟨0, hd ▸ σ.map_zero⟩
  · have he10 : e₁ ≠ 0 := fun h ↦ he₁ (h ▸ Submodule.zero_mem _)
    have hfe₀ := faureMap_ne_zero_and_mk hV T hT he₀ he₁ he₀
    have hfe₁ := faureMap_ne_zero_and_mk hV T hT he₀ he₁ he10
    have hliW : LinearIndependent L ![f e₀, f e₁] := by
      rw [← independent_mk_iff_LinearIndependent hfe₀.1 hfe₁.1, independent_pair_iff_ne,
        hfe₀.2 hfe₀.1, hfe₁.2 hfe₁.1]
      exact fun h ↦ he₁ ((mk_eq_mk_iff_mem_span he10 he₀).mp (T.injective h.symm))
    have hw_ne : f e₀ + d • f e₁ ≠ 0 := fun h ↦ one_ne_zero <|
      Fintype.linearIndependent_iff.mp hliW ![1, d]
        (by rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
            exact h) 0
    have hq_mem : mk L (f e₀ + d • f e₁) hw_ne ∈
        joinLine (T (mk K e₀ he₀)) (T (mk K e₁ he10)) := by
      rw [← hfe₀.2 hfe₀.1, ← hfe₁.2 hfe₁.1]
      have h1 := mk_smul_add_mem_joinLine hfe₀.1 hfe₁.1 1 d (by simpa only [one_smul] using hw_ne)
      simpa only [one_smul] using h1
    let p := T.symm (mk L (f e₀ + d • f e₁) hw_ne)
    have hprep_sub : p.rep ∈ (K ∙ e₀) ⊔ (K ∙ e₁) := by
      have hp_mem : p ∈ joinLine (mk K e₀ he₀) (mk K e₁ he10) :=
        (hT _ _ _).mpr (by simpa only [p, Equiv.apply_symm_apply] using hq_mem)
      rw [← p.mk_rep] at hp_mem
      have hm := (Subspace.mem_submodule_iff _ p.rep_ne_zero).mpr hp_mem
      rwa [submodule_joinLine, submodule_mk, submodule_mk] at hm
    obtain ⟨a, b, hp_eq⟩ := decomp_mem_sup_span hprep_sub
    have hfp : f p.rep = σ a • f e₀ + σ b • f e₁ := by
      change faureMap T hT he₀ e₁ p.rep = _
      rw [← hp_eq, faureMap_add hV T hT he₀ he₁]
      exact congrArg₂ (· + ·) (faureMap_smul_scalar_indep hV T hT he₀ he₁ a e₀)
        (faureMap_smul_scalar_indep hV T hT he₀ he₁ b e₁)
    have hfp_prop := faureMap_ne_zero_and_mk hV T hT he₀ he₁ p.rep_ne_zero
    have hmk_fp : mk L (f p.rep) hfp_prop.1 = mk L (f e₀ + d • f e₁) hw_ne := by
      rw [hfp_prop.2 hfp_prop.1, p.mk_rep, Equiv.apply_symm_apply]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      ((mk_eq_mk_iff_mem_span hfp_prop.1 hw_ne).mp hmk_fp)
    have hc_ne : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hfp_prop.1 hc.symm
    have hcomb : (σ a - c) • f e₀ + (σ b - c * d) • f e₁ = 0 := by
      have heq : σ a • f e₀ + σ b • f e₁ = c • (f e₀ + d • f e₁) := by rw [← hfp, hc]
      rw [smul_add, smul_smul] at heq
      calc (σ a - c) • f e₀ + (σ b - c * d) • f e₁
        _ = (σ a • f e₀ + σ b • f e₁) - (c • f e₀ + (c * d) • f e₁) := by
            simp only [sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr heq
    have hc_coeff := Fintype.linearIndependent_iff.mp hliW ![σ a - c, σ b - c * d]
      (by rw [Fin.sum_univ_two]; exact hcomb)
    have hca : σ a = c := sub_eq_zero.mp (hc_coeff 0)
    have hcb : σ b = c * d := sub_eq_zero.mp (hc_coeff 1)
    have ha_ne : a ≠ 0 := by rintro rfl; rw [σ.map_zero] at hca; exact hc_ne hca.symm
    exact ⟨a⁻¹ * b, by rw [σ.map_mul, map_inv₀, hca, hcb, inv_mul_cancel_left₀ hc_ne]⟩

/-- Scoped `RingHomInvPair` instance for `RingEquiv.toRingHom` over fields. -/
scoped instance (priority := low) instRingHomInvPairToRingHom
    {R₁ R₂ : Type*} [Field R₁] [Field R₂] (e : R₁ ≃+* R₂) :
    RingHomInvPair e.toRingHom e.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv e

/-- Scoped `RingHomInvPair` instance for `(RingEquiv.symm e).toRingHom` over fields. -/
scoped instance (priority := low) instRingHomInvPairSymmToRingHom
    {R₁ R₂ : Type*} [Field R₁] [Field R₂] (e : R₁ ≃+* R₂) :
    RingHomInvPair e.symm.toRingHom e.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm e

/-- **Fundamental Theorem of Projective Geometry**: over fields `K` and `L` with
`3 ≤ Module.rank K V`, every collineation `T : ℙ K V ≃ ℙ L W` is induced by a semilinear
isomorphism `f : V ≃ₛₗ[σ.toRingHom] W` for a field isomorphism `σ : K ≃+* L`. -/
theorem IsCollineation.exists_semilinearEquiv
    (hV : 3 ≤ Module.rank K V) {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T) :
    ∃ (σ : K ≃+* L) (f : V ≃ₛₗ[σ.toRingHom] W),
      T = Projectivization.semilinearMapEquiv f := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : V, e₀ ≠ 0 := by
    obtain ⟨v, hv⟩ := Module.le_rank_iff.mp hV; exact ⟨v 0, hv.ne_zero 0⟩
  obtain ⟨e₁, he₁⟩ := exists_notMem_span_two hV e₀ 0
  have he₁' : e₁ ∉ K ∙ e₀ := fun h ↦ he₁ (Submodule.mem_sup_left h)
  let σ₀ := faureRingHom hV T hT he₀ he₁'
  let σ : K ≃+* L := RingEquiv.ofBijective σ₀
    ⟨σ₀.injective, faureRingHom_surjective hV T hT he₀ he₁'⟩
  let fFun := faureMap T hT he₀ e₁
  have hf_add : ∀ x y : V, fFun (x + y) = fFun x + fFun y := faureMap_add hV T hT he₀ he₁'
  have hf_zero : fFun 0 = 0 := faureMap_zero hV T hT he₀ he₁'
  have hf_smul : ∀ (c : K) (x : V), fFun (c • x) = σ.toRingHom c • fFun x := fun c x ↦
    faureMap_smul_scalar_indep hV T hT he₀ he₁' c x
  let fLin : V →ₛₗ[σ.toRingHom] W := ⟨⟨fFun, hf_add⟩, hf_smul⟩
  have hf_inj : Function.Injective fFun := fun x y hxy ↦ by
    have hneg : fFun (-y) = -fFun y := by
      have ha := hf_add y (-y)
      rw [add_neg_cancel, hf_zero] at ha
      exact eq_neg_of_add_eq_zero_right ha.symm
    have hsub : fFun (x - y) = 0 := by rw [sub_eq_add_neg, hf_add, hneg, hxy, add_neg_cancel]
    by_contra hne
    exact (faureMap_ne_zero_and_mk hV T hT he₀ he₁' (sub_ne_zero.mpr hne)).1 hsub
  have hf_surj : Function.Surjective fFun := fun w ↦ by
    by_cases hw : w = 0
    · exact ⟨0, hw.symm ▸ hf_zero⟩
    · let p := T.symm (mk L w hw)
      have hp_prop := faureMap_ne_zero_and_mk hV T hT he₀ he₁' p.rep_ne_zero
      have hmk : mk L (fFun p.rep) hp_prop.1 = mk L w hw := by
        rw [hp_prop.2 hp_prop.1, p.mk_rep, Equiv.apply_symm_apply]
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp
        ((mk_eq_mk_iff_mem_span hw hp_prop.1).mp hmk.symm)
      obtain ⟨c, hc⟩ := σ.surjective d
      refine ⟨c • p.rep, ?_⟩
      rw [hf_smul, RingEquiv.coe_toRingHom, hc, hd]
  let f : V ≃ₛₗ[σ.toRingHom] W := { fLin, Equiv.ofBijective fFun ⟨hf_inj, hf_surj⟩ with }
  refine ⟨σ, f, Equiv.ext fun p ↦ ?_⟩
  induction p using ind with | h v hv =>
  rw [semilinearMapEquiv_mk]
  exact ((faureMap_ne_zero_and_mk hV T hT he₀ he₁' hv).2 _).symm

/-- Pointwise form of the **Fundamental Theorem of Projective Geometry**: over fields `K` and `L`
with `3 ≤ Module.rank K V`, every collineation `T : ℙ K V ≃ ℙ L W` agrees pointwise with
`semilinearMapEquiv f` for a field isomorphism `σ : K ≃+* L` and `f : V ≃ₛₗ[σ.toRingHom] W`. -/
theorem IsCollineation.exists_semilinearEquiv_apply
    (hV : 3 ≤ Module.rank K V) {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T) :
    ∃ (σ : K ≃+* L) (f : V ≃ₛₗ[σ.toRingHom] W),
      ∀ p : ℙ K V, T p = Projectivization.semilinearMapEquiv f p :=
  let ⟨σ, f, hf⟩ := hT.exists_semilinearEquiv hV
  ⟨σ, f, fun p ↦ DFunLike.congr_fun hf p⟩

end FundamentalTheorem

end Projectivization
