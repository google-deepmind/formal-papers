module

public import PaperLib.RepresentationTheory.PSHAlgebra.Basic
public import PaperLib.RepresentationTheory.PSHAlgebra.GLMultiplicity
public import Mathlib.GroupTheory.DoubleCoset

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Induction.Mackey.Basic

/-!
# Mackey Double-Coset Classification and the PSH-Algebra of Finite General Linear Groups

Geometric Mackey double-coset classification for two-block parabolic subgroups of
$\mathrm{GL}_N(\mathbb{F}_q)$, proof of Zelevinsky's Mackey–Hopf compatibility axiom `glMult_hopf`
for Harish-Chandra parabolic induction multiplicities over an algebraically closed field $K$ of
characteristic $0$, and assembly of the global positive self-adjoint Hopf algebra `glPSHAlgebra` of
finite general linear groups under standard Lean axioms.

## Main declarations

- `RepresentationTheory.PSHAlgebra.glStdSubspace`,
  `RepresentationTheory.PSHAlgebra.finrank_glStdSubspace`,
  `RepresentationTheory.PSHAlgebra.mem_glParabolic_iff_map_glStdSubspace`: standard coordinate
  subspaces $E_m \le \mathbb{F}_q^N$, their dimension, and identification of $P_{a,b}$ as the
  stabilizer of $E_a$.
- `RepresentationTheory.PSHAlgebra.glDoubleCosetPerm`,
  `RepresentationTheory.PSHAlgebra.glDoubleCosetRep`,
  `RepresentationTheory.PSHAlgebra.finrank_inf_map_glDoubleCosetRep`,
  `RepresentationTheory.PSHAlgebra.glDoubleCosetEquiv`: explicit four-block permutation
  representatives $w_k \in \mathrm{GL}_{c+d}(\mathbb{F}_q)$ and bijection between valid subspace
  intersection dimensions $k \in [\max(0, a - d), \min(a, c)]$ and $(P_{c,d}, P_{a,b})$-double
  cosets.
- `RepresentationTheory.PSHAlgebra.glMult_hopf`: Mackey–Hopf compatibility identity for `glMult`.
- `RepresentationTheory.PSHAlgebra.glPSHAlgebra`,
  `RepresentationTheory.PSHAlgebra.glPSHAlgebra_Ω`,
  `RepresentationTheory.PSHAlgebra.glPSHAlgebra_unit`,
  `RepresentationTheory.PSHAlgebra.glPSHAlgebra_mult`: the PSH-algebra of finite general linear
  groups $\bigoplus_{n \ge 0} \mathbb{Z}\,\mathrm{Irr}_K(\mathrm{GL}_n(\mathbb{F}_q))$.

## References

* Ehud Meir, *The Image of Functor Morphing*, arXiv:2603.26368 (2026) (source licensed under CC
  BY 4.0).
-/

public section

namespace RepresentationTheory.PSHAlgebra

open CategoryTheory CategoryTheory.Limits MonoidalCategory Matrix

universe u v

/-! ### Standard coordinate subspaces, parabolic stabilizers, and subspace orbit equivalences -/

section StandardSubspacesAndStabilizers

/-- Standard $m$-dimensional coordinate subspace $E_m \le F^N$ consisting of vectors supported on
the first $m$ coordinates. -/
@[expose] def glStdSubspace (F : Type u) [Field F] (N m : ℕ) : Submodule F (Fin N → F) where
  carrier := {v | ∀ i : Fin N, m ≤ i.val → v i = 0}
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c {x} hx i hi := by simp [hx i hi]

lemma glStdSubspace_def (F : Type u) [Field F] (N m : ℕ) :
    (glStdSubspace F N m : Set (Fin N → F)) = {v | ∀ i : Fin N, m ≤ i.val → v i = 0} := rfl

@[simp, grind =]
lemma mem_glStdSubspace_iff {F : Type u} [Field F] {N m : ℕ} {v : Fin N → F} :
    v ∈ glStdSubspace F N m ↔ ∀ i : Fin N, m ≤ i.val → v i = 0 := Iff.rfl

/-- Dimension of the standard coordinate subspace `glStdSubspace F N m` when $m \le N$. -/
theorem finrank_glStdSubspace (F : Type u) [Field F] {N m : ℕ} (hm : m ≤ N) :
    Module.finrank F (glStdSubspace F N m) = m := by
  let e : glStdSubspace F N m ≃ₗ[F] (Fin m → F) :=
    { toFun := fun v j ↦ v.val ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun u ↦ ⟨fun i ↦ if hi : i.val < m then u ⟨i.val, hi⟩ else 0,
        fun i hi ↦ dite_eq_right_iff.mpr fun hlt ↦ absurd hi (not_le.mpr hlt)⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i.val < m
        · simp [hi]
        · simp [hi, v.property i (not_lt.mp hi)]
      right_inv := fun u ↦ funext fun j ↦ by simp [j.isLt] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma map_glStdSubspace_le_of_mem_glParabolic {F : Type u} [Field F] {a b : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin (a + b)) F} (hg : g ∈ glParabolic F a b) :
    (glStdSubspace F (a + b) a).map (Matrix.toLin' g.val) ≤ glStdSubspace F (a + b) a := by
  rintro _ ⟨v, hv, rfl⟩ k hk
  change (g.val *ᵥ v) k = 0
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : l.val < a
  · have hk_eq : k = Fin.natAdd a ⟨k.val - a, by omega⟩ := by ext; simp; omega
    have hl_eq : l = Fin.castAdd b ⟨l.val, hl⟩ := by ext; simp
    rw [hk_eq, hl_eq, mem_glParabolic_iff.mp hg, zero_mul]
  · rw [hv l (not_lt.mp hl), mul_zero]

/-- An element $g \in \mathrm{GL}_{a+b}(F)$ belongs to $P_{a,b}(F)$ if and only if it stabilizes
the standard $a$-dimensional coordinate subspace `glStdSubspace F (a + b) a`. -/
theorem mem_glParabolic_iff_map_glStdSubspace {F : Type u} [Field F] {a b : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin (a + b)) F) :
    g ∈ glParabolic F a b ↔
      (glStdSubspace F (a + b) a).map (Matrix.toLin' g.val) = glStdSubspace F (a + b) a := by
  constructor
  · intro hg
    refine le_antisymm (map_glStdSubspace_le_of_mem_glParabolic hg) fun v hv ↦ ?_
    have hinv := map_glStdSubspace_le_of_mem_glParabolic ((glParabolic F a b).inv_mem hg)
    have hw : Matrix.toLin' (g⁻¹).val v ∈ glStdSubspace F (a + b) a :=
      hinv (Submodule.mem_map_of_mem hv)
    refine ⟨Matrix.toLin' (g⁻¹).val v, hw, ?_⟩
    change (g.val.mulVecLin ∘ₗ g.inv.mulVecLin) v = v
    rw [← Matrix.mulVecLin_mul, g.val_inv, Matrix.mulVecLin_one, LinearMap.id_apply]
  · intro hmap
    rw [mem_glParabolic_iff]
    intro i j
    let ej : Fin (a + b) → F := Pi.single (Fin.castAdd b j) 1
    have hej : ej ∈ glStdSubspace F (a + b) a := fun k hk ↦ by
      simp only [ej, Pi.single_apply]
      exact ite_eq_right_iff.mpr fun heq ↦ by subst heq; simp at hk; omega
    have himg : Matrix.toLin' g.val ej ∈ glStdSubspace F (a + b) a := by
      rw [← hmap]; exact Submodule.mem_map_of_mem hej
    have hval : g.val.mulVecLin ej (Fin.natAdd a i) = 0 := himg (Fin.natAdd a i) (by simp)
    simpa [ej, Matrix.mulVecLin_apply, Matrix.mulVec_single] using hval

private lemma mem_map_glCast_glParabolic_iff {F : Type u} [Field F] {a b N : ℕ} (hN : a + b = N)
    (g : Matrix.GeneralLinearGroup (Fin N) F) :
    g ∈ (glParabolic F a b).map (glCast hN).toMonoidHom ↔
      (glStdSubspace F N a).map (Matrix.toLin' g.val) = glStdSubspace F N a := by
  subst hN
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_glParabolic_iff_map_glStdSubspace x).mp hx
  · intro hx
    exact ⟨g, (mem_glParabolic_iff_map_glStdSubspace g).mpr hx, rfl⟩

private lemma exists_rel_compl {F : Type u} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {S T : Submodule F V} (hST : S ≤ T) :
    ∃ R : Submodule F V, R ≤ T ∧ Disjoint S R ∧ S ⊔ R = T := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (S.comap T.subtype)
  refine ⟨Q.map T.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.property
  · rw [Submodule.disjoint_def]
    rintro _ hxS ⟨x, hxQ, rfl⟩
    have hx0 : x = 0 := hQ.disjoint.le_bot ⟨hxS, hxQ⟩
    simp [hx0]
  · refine le_antisymm (sup_le hST (by rintro _ ⟨x, _, rfl⟩; exact x.property)) fun v hv ↦ ?_
    have htop : (⟨v, hv⟩ : T) ∈ (S.comap T.subtype) ⊔ Q := by
      rw [hQ.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp htop with ⟨x, hxS, y, hyQ, hxy⟩
    have hv_eq : v = x.val + y.val := (congrArg Subtype.val hxy).symm
    rw [hv_eq]
    exact Submodule.add_mem_sup hxS (Submodule.mem_map_of_mem hyQ)

private noncomputable def fourBlockLinearEquiv {F : Type u} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] {A B C D U : Submodule F V}
    (hAB_disj : Disjoint A B) (hAB_sup : A ⊔ B = U)
    (hUC_disj : Disjoint U C) (hUCD_disj : Disjoint (U ⊔ C) D) (hUCD_sup : (U ⊔ C) ⊔ D = ⊤) :
    ((A × B) × (C × D)) ≃ₗ[F] V :=
  LinearEquiv.ofBijective
    { toFun := fun p ↦ p.1.1.val + p.1.2.val + p.2.1.val + p.2.2.val
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add]; abel }
    ⟨(injective_iff_map_eq_zero _).mpr fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ h0 ↦ by
      have hu : a.val + b.val ∈ U := hAB_sup ▸ Submodule.add_mem_sup a.property b.property
      have huc : a.val + b.val + c.val ∈ U ⊔ C := Submodule.add_mem_sup hu c.property
      have hd0 : d.val = 0 := Submodule.disjoint_def.mp hUCD_disj.symm d.val d.property
        (by rw [show d.val = -(a.val + b.val + c.val) from eq_neg_of_add_eq_zero_right h0]
            exact neg_mem huc)
      have h0' : a.val + b.val + c.val = 0 := by simpa [hd0] using h0
      have hc0 : c.val = 0 := Submodule.disjoint_def.mp hUC_disj.symm c.val c.property
        (by rw [show c.val = -(a.val + b.val) from eq_neg_of_add_eq_zero_right h0']
            exact neg_mem hu)
      have h0'' : a.val + b.val = 0 := by simpa [hc0] using h0'
      have hb0 : b.val = 0 := Submodule.disjoint_def.mp hAB_disj.symm b.val b.property
        (by rw [show b.val = -a.val from eq_neg_of_add_eq_zero_right h0'']
            exact neg_mem a.property)
      have ha0 : a.val = 0 := by simpa [hb0] using h0''
      exact Prod.ext (Prod.ext (Subtype.ext ha0) (Subtype.ext hb0))
        (Prod.ext (Subtype.ext hc0) (Subtype.ext hd0)),
     fun v ↦ by
      have hv_top : v ∈ (U ⊔ C) ⊔ D := hUCD_sup ▸ Submodule.mem_top
      obtain ⟨x, hx, d, hd, rfl⟩ := Submodule.mem_sup.mp hv_top
      obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
      rw [← hAB_sup] at hu
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
      exact ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), (⟨c, hc⟩, ⟨d, hd⟩)⟩, rfl⟩⟩

private lemma exists_linearEquiv_stabilize_map {F : Type u} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (U W₁ W₂ : Submodule F V)
    (hW : Module.finrank F W₁ = Module.finrank F W₂)
    (hI : Module.finrank F ↥(U ⊓ W₁) = Module.finrank F ↥(U ⊓ W₂)) :
    ∃ e : V ≃ₗ[F] V, U.map e.toLinearMap = U ∧ W₁.map e.toLinearMap = W₂ := by
  set A₁ : Submodule F V := U ⊓ W₁
  set A₂ : Submodule F V := U ⊓ W₂
  obtain ⟨B₁, _, hAB₁_disj, hAB₁_sup⟩ := exists_rel_compl (inf_le_left : A₁ ≤ U)
  obtain ⟨B₂, _, hAB₂_disj, hAB₂_sup⟩ := exists_rel_compl (inf_le_left : A₂ ≤ U)
  obtain ⟨C₁, hC₁_le, hAC₁_disj, hAC₁_sup⟩ := exists_rel_compl (inf_le_right : A₁ ≤ W₁)
  obtain ⟨C₂, hC₂_le, hAC₂_disj, hAC₂_sup⟩ := exists_rel_compl (inf_le_right : A₂ ≤ W₂)
  have hUC₁_disj : Disjoint U C₁ := Submodule.disjoint_def.mpr fun x hxU hxC ↦
    Submodule.disjoint_def.mp hAC₁_disj x ⟨hxU, hC₁_le hxC⟩ hxC
  have hUC₂_disj : Disjoint U C₂ := Submodule.disjoint_def.mpr fun x hxU hxC ↦
    Submodule.disjoint_def.mp hAC₂_disj x ⟨hxU, hC₂_le hxC⟩ hxC
  obtain ⟨D₁, hD₁⟩ := Submodule.exists_isCompl (U ⊔ C₁)
  obtain ⟨D₂, hD₂⟩ := Submodule.exists_isCompl (U ⊔ C₂)
  have finrank_add_eq {X Y S : Submodule F V} (hS : X ⊔ Y = S) (hD : Disjoint X Y) :
      Module.finrank F X + Module.finrank F Y = Module.finrank F S := by
    have h := (Submodule.finrank_sup_add_finrank_inf_eq X Y).symm
    rwa [hS, hD.eq_bot, finrank_bot, add_zero] at h
  have hB_dim : Module.finrank F B₁ = Module.finrank F B₂ := by
    have h1 := finrank_add_eq hAB₁_sup hAB₁_disj
    have h2 := finrank_add_eq hAB₂_sup hAB₂_disj
    change Module.finrank F A₁ + Module.finrank F B₁ = Module.finrank F U at h1
    change Module.finrank F A₂ + Module.finrank F B₂ = Module.finrank F U at h2; omega
  have hC_dim : Module.finrank F C₁ = Module.finrank F C₂ := by
    have h1 := finrank_add_eq hAC₁_sup hAC₁_disj
    have h2 := finrank_add_eq hAC₂_sup hAC₂_disj
    change Module.finrank F A₁ + Module.finrank F C₁ = Module.finrank F W₁ at h1
    change Module.finrank F A₂ + Module.finrank F C₂ = Module.finrank F W₂ at h2; omega
  have hUC_dim : Module.finrank F ↥(U ⊔ C₁) = Module.finrank F ↥(U ⊔ C₂) := by
    have h1 := finrank_add_eq rfl hUC₁_disj; have h2 := finrank_add_eq rfl hUC₂_disj; omega
  have hD_dim : Module.finrank F D₁ = Module.finrank F D₂ := by
    have h1 := finrank_add_eq hD₁.sup_eq_top hD₁.disjoint
    have h2 := finrank_add_eq hD₂.sup_eq_top hD₂.disjoint; omega
  let eA := LinearEquiv.ofFinrankEq A₁ A₂ hI
  let eB := LinearEquiv.ofFinrankEq B₁ B₂ hB_dim
  let eC := LinearEquiv.ofFinrankEq C₁ C₂ hC_dim
  let eD := LinearEquiv.ofFinrankEq D₁ D₂ hD_dim
  let Φ₁ := fourBlockLinearEquiv hAB₁_disj hAB₁_sup hUC₁_disj hD₁.disjoint hD₁.sup_eq_top
  let Φ₂ := fourBlockLinearEquiv hAB₂_disj hAB₂_sup hUC₂_disj hD₂.disjoint hD₂.sup_eq_top
  let e : V ≃ₗ[F] V := Φ₁.symm.trans (((eA.prodCongr eB).prodCongr (eC.prodCongr eD)).trans Φ₂)
  have he_apply (a : A₁) (b : B₁) (c : C₁) (d : D₁) :
      e (a.val + b.val + c.val + d.val) = (eA a).val + (eB b).val + (eC c).val + (eD d).val := by
    have hinv : Φ₁ ((a, b), (c, d)) = a.val + b.val + c.val + d.val := rfl
    rw [← hinv]; dsimp only [e]
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]; rfl
  refine ⟨e, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; rw [← hAB₁_sup] at hu
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    have hval := by simpa using he_apply ⟨a, ha⟩ ⟨b, hb⟩ 0 0
    change e (a + b) ∈ U; rw [map_add, hval, ← hAB₂_sup]
    exact Submodule.add_mem_sup (eA ⟨a, ha⟩).property (eB ⟨b, hb⟩).property
  · intro u hu; rw [← hAB₂_sup] at hu
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := Submodule.mem_sup.mp hu
    refine ⟨(eA.symm ⟨a₂, ha₂⟩).val + (eB.symm ⟨b₂, hb₂⟩).val,
      hAB₁_sup ▸ Submodule.add_mem_sup (eA.symm ⟨a₂, ha₂⟩).property
        (eB.symm ⟨b₂, hb₂⟩).property, ?_⟩
    simpa using he_apply (eA.symm ⟨a₂, ha₂⟩) (eB.symm ⟨b₂, hb₂⟩) 0 0
  · rintro _ ⟨w, hw, rfl⟩; rw [← hAC₁_sup] at hw
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hw
    have hval := by simpa using he_apply ⟨a, ha⟩ 0 ⟨c, hc⟩ 0
    change e (a + c) ∈ W₂; rw [map_add, hval, ← hAC₂_sup]
    exact Submodule.add_mem_sup (eA ⟨a, ha⟩).property (eC ⟨c, hc⟩).property
  · intro w hw; rw [← hAC₂_sup] at hw
    obtain ⟨a₂, ha₂, c₂, hc₂, rfl⟩ := Submodule.mem_sup.mp hw
    refine ⟨(eA.symm ⟨a₂, ha₂⟩).val + (eC.symm ⟨c₂, hc₂⟩).val,
      hAC₁_sup ▸ Submodule.add_mem_sup (eA.symm ⟨a₂, ha₂⟩).property
        (eC.symm ⟨c₂, hc₂⟩).property, ?_⟩
    simpa using he_apply (eA.symm ⟨a₂, ha₂⟩) 0 (eC.symm ⟨c₂, hc₂⟩) 0

end StandardSubspacesAndStabilizers

/-! ### Four-block permutation representatives and double-coset classification -/

section DoubleCosetClassification

private def blockEquivCD {c d k₁ k₂ k₃ k₄ : ℕ} (hc : k₁ + k₂ = c) (hd : k₃ + k₄ = d) :
    ((Fin k₁ ⊕ Fin k₂) ⊕ (Fin k₃ ⊕ Fin k₄)) ≃ Fin (c + d) :=
  ((finSumFinEquiv.trans (finCongr hc)).sumCongr (finSumFinEquiv.trans (finCongr hd))).trans
    finSumFinEquiv

private def blockEquivAB {a b c d k₁ k₂ k₃ k₄ : ℕ} (h : a + b = c + d)
    (ha : k₁ + k₃ = a) (hb : k₂ + k₄ = b) :
    ((Fin k₁ ⊕ Fin k₃) ⊕ (Fin k₂ ⊕ Fin k₄)) ≃ Fin (c + d) :=
  (((finSumFinEquiv.trans (finCongr ha)).sumCongr (finSumFinEquiv.trans (finCongr hb))).trans
    finSumFinEquiv).trans (finCongr h)

private def swapMidBlocks (k₁ k₂ k₃ k₄ : ℕ) :
    ((Fin k₁ ⊕ Fin k₃) ⊕ (Fin k₂ ⊕ Fin k₄)) ≃ ((Fin k₁ ⊕ Fin k₂) ⊕ (Fin k₃ ⊕ Fin k₄)) where
  toFun x := match x with
    | Sum.inl (Sum.inl i₁) => Sum.inl (Sum.inl i₁)
    | Sum.inl (Sum.inr i₃) => Sum.inr (Sum.inl i₃)
    | Sum.inr (Sum.inl i₂) => Sum.inl (Sum.inr i₂)
    | Sum.inr (Sum.inr i₄) => Sum.inr (Sum.inr i₄)
  invFun y := match y with
    | Sum.inl (Sum.inl i₁) => Sum.inl (Sum.inl i₁)
    | Sum.inl (Sum.inr i₂) => Sum.inr (Sum.inl i₂)
    | Sum.inr (Sum.inl i₃) => Sum.inl (Sum.inr i₃)
    | Sum.inr (Sum.inr i₄) => Sum.inr (Sum.inr i₄)
  left_inv := by rintro ((_ | _) | (_ | _)) <;> rfl
  right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl

/-- Four-block coordinate permutation in `Equiv.Perm (Fin (c + d))` exchanging the middle two
blocks of sizes $a - k$ and $c - k$ for $k \in [\max(0, a - d), \min(a, c)]$. -/
def glDoubleCosetPerm {a b c d : ℕ} (h : a + b = c + d)
    (k : {k // k ∈ Finset.Icc (a - d) (min a c)}) : Equiv.Perm (Fin (c + d)) :=
  let hk := Finset.mem_Icc.mp k.property
  (blockEquivAB h (by omega : k.val + (a - k.val) = a)
      (by omega : (c - k.val) + (d - (a - k.val)) = b)).symm.trans
    ((swapMidBlocks k.val (c - k.val) (a - k.val) (d - (a - k.val))).trans
      (blockEquivCD (by omega : k.val + (c - k.val) = c)
        (by omega : (a - k.val) + (d - (a - k.val)) = d)))

private lemma glDoubleCosetPerm_apply {a b c d : ℕ} (h : a + b = c + d)
    (k : {k // k ∈ Finset.Icc (a - d) (min a c)})
    {ha : k.val + (a - k.val) = a} {hb : (c - k.val) + (d - (a - k.val)) = b}
    {hc : k.val + (c - k.val) = c} {hd : (a - k.val) + (d - (a - k.val)) = d}
    (x : (Fin k.val ⊕ Fin (a - k.val)) ⊕ (Fin (c - k.val) ⊕ Fin (d - (a - k.val)))) :
    glDoubleCosetPerm h k (blockEquivAB h ha hb x) =
      blockEquivCD hc hd (swapMidBlocks k.val (c - k.val) (a - k.val) (d - (a - k.val)) x) := by
  dsimp only [glDoubleCosetPerm]
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]

/-- Explicit permutation-matrix representative $w_k \in \mathrm{GL}_{c+d}(R)$ of the
$(P_{c,d}, P_{a,b})$-double coset of intersection dimension $k$. -/
@[expose] def glDoubleCosetRep (R : Type u) [CommRing R] {a b c d : ℕ} (h : a + b = c + d)
    (k : {k // k ∈ Finset.Icc (a - d) (min a c)}) :
    Matrix.GeneralLinearGroup (Fin (c + d)) R :=
  glPerm R (glDoubleCosetPerm h k)

lemma glDoubleCosetRep_def (R : Type u) [CommRing R] {a b c d : ℕ} (h : a + b = c + d)
    (k : {k // k ∈ Finset.Icc (a - d) (min a c)}) :
    glDoubleCosetRep R h k = glPerm R (glDoubleCosetPerm h k) := rfl

private lemma glPerm_inv_conj_coe {R : Type u} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (g : Matrix.GeneralLinearGroup n R) :
    ((glPerm R σ)⁻¹ * g * glPerm R σ).val = Matrix.reindex σ⁻¹ σ⁻¹ g.val := by
  calc ((glPerm R σ)⁻¹ * g * glPerm R σ).val
      = (glPerm R σ⁻¹ * g * (glPerm R σ⁻¹)⁻¹).val := by rw [glPerm_inv, glPerm_inv, inv_inv]
    _ = Matrix.reindex σ⁻¹ σ⁻¹ g.val := glPerm_conj_coe σ⁻¹ g

private lemma inf_map_glDoubleCosetRep_glStdSubspace (Fq : Type u) [Field Fq]
    {a b c d : ℕ} (h : a + b = c + d) (k : {k // k ∈ Finset.Icc (a - d) (min a c)}) :
    glStdSubspace Fq (c + d) c ⊓
        (glStdSubspace Fq (c + d) a).map (Matrix.toLin' (glDoubleCosetRep Fq h k).val) =
      glStdSubspace Fq (c + d) k.val := by
  have hk := Finset.mem_Icc.mp k.property
  let σ := glDoubleCosetPerm h k
  let eCD := blockEquivCD (by omega : k.val + (c - k.val) = c)
    (by omega : (a - k.val) + (d - (a - k.val)) = d)
  let eAB := blockEquivAB h (by omega : k.val + (a - k.val) = a)
    (by omega : (c - k.val) + (d - (a - k.val)) = b)
  have hσ_apply : ∀ x, σ (eAB x) = eCD (swapMidBlocks _ _ _ _ x) := fun x ↦
    glDoubleCosetPerm_apply h k x
  have hmem_map : ∀ v : Fin (c + d) → Fq,
      v ∈ (glStdSubspace Fq (c + d) a).map (Matrix.toLin' (glDoubleCosetRep Fq h k).val) ↔
        ∀ j : Fin (c + d), a ≤ j.val → v (σ j) = 0 := fun v ↦ by
    constructor
    · rintro ⟨u, hu, rfl⟩ j hj
      change ((glPerm Fq σ).val *ᵥ u) (σ j) = 0
      rw [glPerm_mulVec]
      simpa [Equiv.symm_apply_apply] using hu j hj
    · intro hv
      refine ⟨(glPerm Fq σ⁻¹).val *ᵥ v, fun j hj ↦ ?_, ?_⟩
      · rw [glPerm_mulVec]; exact hv j hj
      · change (glPerm Fq σ).val *ᵥ ((glPerm Fq σ⁻¹).val *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← glPerm_inv, mul_inv_cancel,
          Units.val_one, Matrix.one_mulVec]
  ext v
  rw [Submodule.mem_inf, hmem_map, mem_glStdSubspace_iff, mem_glStdSubspace_iff]
  constructor
  · rintro ⟨hvc, hva⟩ i hi
    by_cases hic : c ≤ i.val
    · exact hvc i hic
    · let i₂ : Fin (c - k.val) := ⟨i.val - k.val, by omega⟩
      have hi_eq : eCD (Sum.inl (Sum.inr i₂)) = i := by
        ext; simp [eCD, blockEquivCD, i₂]; omega
      have hσ_eq : σ (eAB (Sum.inr (Sum.inl i₂))) = i := by
        rw [hσ_apply]; exact hi_eq
      have hj_ge : a ≤ (eAB (Sum.inr (Sum.inl i₂))).val := by
        simp [eAB, blockEquivAB]
      rw [← hσ_eq]
      exact hva _ hj_ge
  · intro hvk
    refine ⟨fun i hi ↦ hvk i (by omega), fun j hj ↦ ?_⟩
    obtain ⟨x, rfl⟩ := eAB.surjective j
    rcases x with (i₁ | i₃) | (i₂ | i₄)
    · exfalso; simp [eAB, blockEquivAB] at hj; omega
    · exfalso; simp [eAB, blockEquivAB] at hj; omega
    · rw [hσ_apply]
      exact hvk _ (by
        change k.val ≤ (eCD (Sum.inl (Sum.inr i₂))).val
        simp [eCD, blockEquivCD])
    · rw [hσ_apply]
      exact hvk _ (by
        change k.val ≤ (eCD (Sum.inr (Sum.inr i₄))).val
        simp only [eCD, blockEquivCD, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
          finCongr_apply, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_cast]
        omega)

/-- The subspace intersection $E_c \cap w_k(E_a)$ has dimension $k$. -/
theorem finrank_inf_map_glDoubleCosetRep (Fq : Type u) [Field Fq]
    {a b c d : ℕ} (h : a + b = c + d) (k : {k // k ∈ Finset.Icc (a - d) (min a c)}) :
    Module.finrank Fq
      ↥(glStdSubspace Fq (c + d) c ⊓
          (glStdSubspace Fq (c + d) a).map (Matrix.toLin' (glDoubleCosetRep Fq h k).val)) =
      k.val := by
  have hk := Finset.mem_Icc.mp k.property
  rw [inf_map_glDoubleCosetRep_glStdSubspace, finrank_glStdSubspace Fq (by omega)]

private lemma finrank_inf_eq_of_doubleCoset_eq (Fq : Type u) [Field Fq]
    {a b c d : ℕ} (h : a + b = c + d)
    {g₁ g₂ : Matrix.GeneralLinearGroup (Fin (c + d)) Fq}
    (heq : DoubleCoset.mk (glParabolic Fq c d)
        ((glParabolic Fq a b).map (glCast h).toMonoidHom) g₁ =
      DoubleCoset.mk (glParabolic Fq c d)
        ((glParabolic Fq a b).map (glCast h).toMonoidHom) g₂) :
    Module.finrank Fq
        ↥(glStdSubspace Fq (c + d) c ⊓ (glStdSubspace Fq (c + d) a).map (Matrix.toLin' g₁.val)) =
      Module.finrank Fq
        ↥(glStdSubspace Fq (c + d) c ⊓
          (glStdSubspace Fq (c + d) a).map (Matrix.toLin' g₂.val)) := by
  obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := DoubleCoset.eq.mp heq
  have hp₁_stab := (mem_glParabolic_iff_map_glStdSubspace p₁).mp hp₁
  have hp₂_stab := (mem_map_glCast_glParabolic_iff h p₂).mp hp₂
  have hmap_g : (glStdSubspace Fq (c + d) a).map (Matrix.toLin' (p₁ * g₁ * p₂).val) =
      ((glStdSubspace Fq (c + d) a).map (Matrix.toLin' g₁.val)).map (Matrix.toLin' p₁.val) := by
    change (glStdSubspace Fq (c + d) a).map (p₁ * g₁ * p₂).val.mulVecLin =
      ((glStdSubspace Fq (c + d) a).map g₁.val.mulVecLin).map p₁.val.mulVecLin
    have hp₂' : (glStdSubspace Fq (c + d) a).map p₂.val.mulVecLin = glStdSubspace Fq (c + d) a :=
      hp₂_stab
    rw [Units.val_mul, Units.val_mul, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul,
      Submodule.map_comp, hp₂', Submodule.map_comp]
  rw [hmap_g]
  let ep₁ : (Fin (c + d) → Fq) ≃ₗ[Fq] (Fin (c + d) → Fq) :=
    (Matrix.GeneralLinearGroup.toLin p₁).toLinearEquiv
  have hep₁ : ep₁.toLinearMap = Matrix.toLin' p₁.val := rfl
  have hinf_map :
      (glStdSubspace Fq (c + d) c ⊓ (glStdSubspace Fq (c + d) a).map (Matrix.toLin' g₁.val)).map
        ep₁.toLinearMap =
      glStdSubspace Fq (c + d) c ⊓
        ((glStdSubspace Fq (c + d) a).map (Matrix.toLin' g₁.val)).map (Matrix.toLin' p₁.val) := by
    ext v
    simp only [Submodule.mem_map, Submodule.mem_inf, hep₁]
    constructor
    · rintro ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
      exact ⟨hp₁_stab ▸ Submodule.mem_map_of_mem hu₁, ⟨_, hu₂, rfl⟩⟩
    · rintro ⟨hv₁, u, hu₂, rfl⟩
      refine ⟨u, ⟨?_, hu₂⟩, rfl⟩
      have hmem : ep₁ u ∈ (glStdSubspace Fq (c + d) c).map ep₁.toLinearMap := by
        rwa [hep₁, hp₁_stab]
      rcases hmem with ⟨u', hu', heq'⟩
      rwa [← ep₁.injective heq']
  rw [← hinf_map]
  exact (ep₁.submoduleMap
    (glStdSubspace Fq (c + d) c ⊓
      (glStdSubspace Fq (c + d) a).map (Matrix.toLin' g₁.val))).finrank_eq

/-- Canonical bijection between valid subspace intersection dimensions
$k \in [\max(0, a - d), \min(a, c)]$ and $(P_{c,d}, P_{a,b})$-double cosets in
$\mathrm{GL}_{c+d}(\mathbb{F}_q)$ sending $k$ to the double coset of `glDoubleCosetRep Fq h k`. -/
@[expose] noncomputable def glDoubleCosetEquiv (Fq : Type u) [Field Fq]
    {a b c d : ℕ} (h : a + b = c + d) :
    {k // k ∈ Finset.Icc (a - d) (min a c)} ≃
      DoubleCoset.Quotient
        (glParabolic Fq c d : Set (Matrix.GeneralLinearGroup (Fin (c + d)) Fq))
        ((glParabolic Fq a b).map (glCast h).toMonoidHom :
          Set (Matrix.GeneralLinearGroup (Fin (c + d)) Fq)) :=
  Equiv.ofBijective
    (fun k ↦ DoubleCoset.mk (glParabolic Fq c d)
      ((glParabolic Fq a b).map (glCast h).toMonoidHom) (glDoubleCosetRep Fq h k))
    ⟨fun k₁ k₂ heq ↦ Subtype.ext <| by
      have hdim := finrank_inf_eq_of_doubleCoset_eq Fq h heq
      rwa [finrank_inf_map_glDoubleCosetRep, finrank_inf_map_glDoubleCosetRep] at hdim,
     fun D ↦ by
      obtain ⟨g, rfl⟩ := Quot.mk_surjective D
      set Ec := glStdSubspace Fq (c + d) c
      set Ea := glStdSubspace Fq (c + d) a
      let eg : (Fin (c + d) → Fq) ≃ₗ[Fq] (Fin (c + d) → Fq) :=
        (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
      set W := Ea.map (Matrix.toLin' g.val)
      have hEc_dim : Module.finrank Fq Ec = c := finrank_glStdSubspace Fq (by omega)
      have hEa_dim : Module.finrank Fq Ea = a := finrank_glStdSubspace Fq (by omega)
      have hW_dim : Module.finrank Fq W = a :=
        (eg.submoduleMap Ea).finrank_eq.symm.trans hEa_dim
      set k₀ := Module.finrank Fq ↥(Ec ⊓ W)
      have hk₀_le_c : k₀ ≤ c := hEc_dim ▸ Submodule.finrank_mono inf_le_left
      have hk₀_le_a : k₀ ≤ a := hW_dim ▸ Submodule.finrank_mono inf_le_right
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq Ec W
      have hsup_le : Module.finrank Fq ↥(Ec ⊔ W) ≤ c + d := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (Ec ⊔ W)
      have hk₀_mem : k₀ ∈ Finset.Icc (a - d) (min a c) :=
        Finset.mem_Icc.mpr ⟨by omega, le_min hk₀_le_a hk₀_le_c⟩
      let k : {k // k ∈ Finset.Icc (a - d) (min a c)} := ⟨k₀, hk₀_mem⟩
      let wk := glDoubleCosetRep Fq h k
      let ewk : (Fin (c + d) → Fq) ≃ₗ[Fq] (Fin (c + d) → Fq) :=
        (Matrix.GeneralLinearGroup.toLin wk).toLinearEquiv
      set Wk := Ea.map (Matrix.toLin' wk.val)
      have hWk_dim : Module.finrank Fq Wk = a :=
        (ewk.submoduleMap Ea).finrank_eq.symm.trans hEa_dim
      have hI_eq : Module.finrank Fq ↥(Ec ⊓ Wk) = Module.finrank Fq ↥(Ec ⊓ W) :=
        finrank_inf_map_glDoubleCosetRep Fq h k
      obtain ⟨eT, hT_Ec, hT_W⟩ :=
        exists_linearEquiv_stabilize_map Ec Wk W (hWk_dim.trans hW_dim.symm) hI_eq
      let p₁ : Matrix.GeneralLinearGroup (Fin (c + d)) Fq :=
        Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv eT)
      have hp₁_lin : Matrix.toLin' p₁.val = eT.toLinearMap :=
        congrArg Units.val (Matrix.GeneralLinearGroup.toLin.apply_symm_apply _)
      have hp₁_mem : p₁ ∈ glParabolic Fq c d :=
        (mem_glParabolic_iff_map_glStdSubspace p₁).mpr (hp₁_lin ▸ hT_Ec)
      let p₂ : Matrix.GeneralLinearGroup (Fin (c + d)) Fq := (p₁ * wk)⁻¹ * g
      have hp₂_mem : p₂ ∈ (glParabolic Fq a b).map (glCast h).toMonoidHom := by
        rw [mem_map_glCast_glParabolic_iff h]
        have hmul : (p₁ * wk) * p₂ = g := mul_inv_cancel_left (p₁ * wk) g
        have hmap_eq : (Ea.map (Matrix.toLin' p₂.val)).map (Matrix.toLin' (p₁ * wk).val) =
            Ea.map (Matrix.toLin' (p₁ * wk).val) := by
          change (Ea.map p₂.val.mulVecLin).map (p₁ * wk).val.mulVecLin =
            Ea.map (p₁ * wk).val.mulVecLin
          have hp₁_lin' : p₁.val.mulVecLin = eT.toLinearMap := hp₁_lin
          rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← Units.val_mul, hmul,
            Units.val_mul, Matrix.mulVecLin_mul, Submodule.map_comp, hp₁_lin']
          exact hT_W.symm
        let epw : (Fin (c + d) → Fq) ≃ₗ[Fq] (Fin (c + d) → Fq) :=
          (Matrix.GeneralLinearGroup.toLin (p₁ * wk)).toLinearEquiv
        exact Submodule.map_injective_of_injective epw.injective hmap_eq
      refine ⟨k, DoubleCoset.eq.mpr ⟨p₁, hp₁_mem, p₂, hp₂_mem, ?_⟩⟩
      change g = (p₁ * wk) * ((p₁ * wk)⁻¹ * g)
      exact (mul_inv_cancel_left (p₁ * wk) g).symm⟩

theorem glDoubleCosetEquiv_apply (Fq : Type u) [Field Fq]
    {a b c d : ℕ} (h : a + b = c + d) (k : {k // k ∈ Finset.Icc (a - d) (min a c)}) :
    glDoubleCosetEquiv Fq h k =
      DoubleCoset.mk (glParabolic Fq c d)
        ((glParabolic Fq a b).map (glCast h).toMonoidHom) (glDoubleCosetRep Fq h k) :=
  rfl

end DoubleCosetClassification

/-! ### Explicit Mackey class-function pairing and block intersection parameterization -/

section MackeyIntersectionAndCharacters

private lemma indTerm_mackey_rep {K₀ : Type v} [Zero K₀] {G : Type u} [Group G]
    (s : G) (H P : Subgroup G) (f : H → K₀) (x u : P) :
    Function.indTerm f (x : G) ((u : G) * s) =
      Function.indTerm (TauCeti.mackeyClassFun s H P f) x u := by
  classical
  have hconj : ((u : G) * s)⁻¹ * (x : G) * ((u : G) * s) =
      s⁻¹ * ((u⁻¹ * x * u : P) : G) * s := by
    push_cast; group
  have hiff : ((u : G) * s)⁻¹ * (x : G) * ((u : G) * s) ∈ H ↔
      u⁻¹ * x * u ∈ (TauCeti.mackeySubgroup s H P).subgroupOf P := by
    rw [hconj, Subgroup.mem_subgroupOf, TauCeti.mem_mackeySubgroup_iff]
    exact ⟨fun hm ↦ ⟨SetLike.coe_mem _, hm⟩, fun hm ↦ hm.2⟩
  rw [Function.indTerm_apply, Function.indTerm_apply]
  by_cases h₁ : ((u : G) * s)⁻¹ * (x : G) * ((u : G) * s) ∈ H
  · rw [dite_eq_left h₁, dite_eq_left (hiff.mp h₁), TauCeti.mackeyClassFun_apply]
    exact congrArg f (Subtype.ext (by rw [TauCeti.coe_mackeyToH_apply]; exact hconj))
  · rw [dite_eq_right h₁, dite_eq_right (mt hiff.mpr h₁)]

private lemma indClassFunction_comap_mackey_of_equiv {K₀ : Type v} [Semiring K₀]
    {G : Type u} [Group G] [Finite G] {H P : Subgroup G} {ι : Type*} [Fintype ι]
    (w : ι → G) (e : ι ≃ DoubleCoset.Quotient (P : Set G) (H : Set G))
    (he : ∀ i, e i = DoubleCoset.mk P H (w i)) (f : TauCeti.ClassFunction K₀ H) :
    TauCeti.ClassFunction.comap P.subtype (Subgroup.indClassFunction H f) =
      ∑ i : ι,
        Subgroup.indClassFunction ((TauCeti.mackeySubgroup (w i) H P).subgroupOf P)
          (TauCeti.mackeyClassFunction (w i) H P f) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let r : DoubleCoset.Quotient (P : Set G) (H : Set G) → G := fun D ↦ w (e.symm D)
  have hr : ∀ D, DoubleCoset.mk P H (r D) = D := fun D ↦ by
    dsimp only [r]; rw [← he]; exact e.apply_symm_apply D
  let _ : Fintype (DoubleCoset.Quotient (P : Set G) (H : Set G)) := Fintype.ofFinite _
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let _ (D : DoubleCoset.Quotient (P : Set G) (H : Set G)) :
      Fintype (P ⧸ (TauCeti.mackeySubgroup (r D) H P).subgroupOf P) := Fintype.ofFinite _
  refine Subtype.ext <| funext fun x ↦ ?_
  rw [TauCeti.ClassFunction.comap_apply, Subgroup.indClassFunction_apply, Subgroup.coe_subtype]
  simp only [Submodule.coe_sum, Finset.sum_apply, Subgroup.indClassFunction_apply,
    TauCeti.mackeyClassFunction_coe]
  calc Subgroup.indClassFun H f.val (x : G)
      = ∑ t : G ⧸ H, Function.indTerm f.val (x : G) t.out := by
        rw [Subgroup.indClassFun_apply]
        exact Finset.sum_congr rfl fun t _ ↦ (Function.indTerm_apply _ _ _).symm
    _ = ∑ D : DoubleCoset.Quotient (P : Set G) (H : Set G),
          ∑ u : P ⧸ (TauCeti.mackeySubgroup (r D) H P).subgroupOf P,
            Function.indTerm f.val (x : G) ((u.out : G) * r D) := by
        rw [TauCeti.sum_mackeyQuotientEquiv H P r hr]
        refine Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        refine Function.indTerm_eq_of_mk_eq f.val f.property _ _ _ ?_
        rw [QuotientGroup.out_eq']
        exact (TauCeti.mackeyQuotientEquiv_apply H P r hr ⟨D, u⟩).trans
          (TauCeti.mackeyCoset_out _ _ _ _)
    _ = ∑ D : DoubleCoset.Quotient (P : Set G) (H : Set G),
          Subgroup.indClassFun ((TauCeti.mackeySubgroup (r D) H P).subgroupOf P)
            (TauCeti.mackeyClassFun (r D) H P f.val) x :=
        Finset.sum_congr rfl fun D _ ↦ by
          rw [Subgroup.indClassFun_apply]
          exact Finset.sum_congr rfl fun u _ ↦
            (indTerm_mackey_rep (r D) H P f.val x u.out).trans (Function.indTerm_apply _ _ _)
    _ = ∑ i : ι,
          Subgroup.indClassFun ((TauCeti.mackeySubgroup (w i) H P).subgroupOf P)
            (TauCeti.mackeyClassFun (w i) H P f.val) x := by
        refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
        have hri : r (e i) = w i := congrArg w (e.symm_apply_apply i)
        rw [hri]

private lemma characterPairing_indClassFunction_mackey_of_equiv {K₀ : Type v} [Field K₀]
    {G : Type u} [Group G] [Fintype G] (hG : IsUnit (Nat.card G : K₀))
    {H P : Subgroup G} {ι : Type*} [Fintype ι]
    (w : ι → G) [∀ i, Fintype (TauCeti.mackeySubgroup (w i) H P)]
    (e : ι ≃ DoubleCoset.Quotient (P : Set G) (H : Set G))
    (he : ∀ i, e i = DoubleCoset.mk P H (w i))
    (fP : TauCeti.ClassFunction K₀ P) (fH : TauCeti.ClassFunction K₀ H) :
    TauCeti.ClassFunction.characterPairing
        (Subgroup.indClassFunction P fP) (Subgroup.indClassFunction H fH) =
      ∑ i : ι,
        (Nat.card (TauCeti.mackeySubgroup (w i) H P) : K₀)⁻¹ *
          ∑ y : TauCeti.mackeySubgroup (w i) H P,
            fP.val ⟨y.val, (TauCeti.mem_mackeySubgroup_iff.mp y.property).1⟩ *
              fH.val ⟨(w i)⁻¹ * y.val * w i,
                (TauCeti.mem_mackeySubgroup_iff.mp y.property).2⟩⁻¹ := by
  classical
  have hP : IsUnit (Nat.card P : K₀) := TauCeti.isUnit_natCard_subgroup P hG
  rw [TauCeti.characterPairing_ind hG fP (Subgroup.indClassFunction H fH),
    indClassFunction_comap_mackey_of_equiv w e he fH, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let Mi := (TauCeti.mackeySubgroup (w i) H P).subgroupOf P
  rw [TauCeti.ClassFunction.characterPairing_symm fP,
    TauCeti.characterPairing_ind hP (TauCeti.mackeyClassFunction (w i) H P fH) fP,
    TauCeti.ClassFunction.characterPairing_symm,
    TauCeti.ClassFunction.characterPairing_apply]
  let eMi : TauCeti.mackeySubgroup (w i) H P ≃* Mi :=
    (Subgroup.subgroupOfEquivOfLe TauCeti.mackeySubgroup_le_right).symm
  rw [← Nat.card_congr eMi.toEquiv]
  congr 1
  refine (Fintype.sum_equiv eMi.toEquiv _ _ fun y ↦ ?_).symm
  simp only [TauCeti.ClassFunction.comap_apply, Subgroup.coe_subtype,
    TauCeti.mackeyClassFunction_coe, TauCeti.mackeyClassFun_apply]
  have hfP_eq : fP.val ⟨y.val, (TauCeti.mem_mackeySubgroup_iff.mp y.property).1⟩ =
      fP.val (eMi.toEquiv y) :=
    rfl
  have hfH_eq :
      fH.val ⟨(w i)⁻¹ * y.val * w i, (TauCeti.mem_mackeySubgroup_iff.mp y.property).2⟩⁻¹ =
        fH.val (TauCeti.mackeyToH (w i) H P (eMi.toEquiv y)⁻¹) := by
    rw [map_inv]
    exact congrArg (fun z : H ↦ fH.val z⁻¹)
      (Subtype.ext (by rw [TauCeti.coe_mackeyToH_apply]; rfl))
  rw [hfP_eq, hfH_eq]

private abbrev MackeyParam (Fq : Type u) [CommRing Fq] (k₁ k₂ k₃ k₄ : ℕ) : Type u :=
  (Matrix.GeneralLinearGroup (Fin k₁) Fq × Matrix.GeneralLinearGroup (Fin k₂) Fq ×
    Matrix.GeneralLinearGroup (Fin k₃) Fq × Matrix.GeneralLinearGroup (Fin k₄) Fq) ×
  (Matrix (Fin k₁) (Fin k₂) Fq × Matrix (Fin k₃) (Fin k₄) Fq ×
    Matrix (Fin k₁) (Fin k₃) Fq × Matrix (Fin k₂) (Fin k₄) Fq ×
    Matrix (Fin k₁) (Fin k₄) Fq)

private def mackeyUpperRight {R : Type u} [CommRing R] {m n p₁ p₂ q₁ q₂ : ℕ}
    (hp : p₁ + p₂ = m) (hq : q₁ + q₂ = n)
    (A : Matrix (Fin p₁) (Fin q₁) R) (B : Matrix (Fin p₁) (Fin q₂) R)
    (D : Matrix (Fin p₂) (Fin q₂) R) : Matrix (Fin m) (Fin n) R :=
  Matrix.reindex (finSumFinEquiv.trans (finCongr hp)) (finSumFinEquiv.trans (finCongr hq))
    (Matrix.fromBlocks A B 0 D)

private lemma mackeyConj_upperBlockGL {Fq : Type u} [CommRing Fq] {a b c d : ℕ}
    (h : a + b = c + d) (k : {k // k ∈ Finset.Icc (a - d) (min a c)})
    (p : MackeyParam Fq k.val (c - k.val) (a - k.val) (d - (a - k.val))) :
    let hk := Finset.mem_Icc.mp k.property
    let hc : k.val + (c - k.val) = c := by omega
    let hd : (a - k.val) + (d - (a - k.val)) = d := by omega
    let ha : k.val + (a - k.val) = a := by omega
    let hb : (c - k.val) + (d - (a - k.val)) = b := by omega
    let uC := glCast hc (upperBlockGL p.1.1 p.2.1 p.1.2.1)
    let uD := glCast hd (upperBlockGL p.1.2.2.1 p.2.2.1 p.1.2.2.2)
    let xCD := mackeyUpperRight hc hd p.2.2.2.1 p.2.2.2.2.2 p.2.2.2.2.1
    let uA := glCast ha (upperBlockGL p.1.1 p.2.2.2.1 p.1.2.2.1)
    let uB := glCast hb (upperBlockGL p.1.2.1 p.2.2.2.2.1 p.1.2.2.2)
    let xAB := mackeyUpperRight ha hb p.2.1 p.2.2.2.2.2 p.2.2.1
    (glDoubleCosetRep Fq h k)⁻¹ * upperBlockGL uC xCD uD * glDoubleCosetRep Fq h k =
      glCast h (upperBlockGL uA xAB uB) := by
  have hk := Finset.mem_Icc.mp k.property
  set hc : k.val + (c - k.val) = c := by omega
  set hd : (a - k.val) + (d - (a - k.val)) = d := by omega
  set ha : k.val + (a - k.val) = a := by omega
  set hb : (c - k.val) + (d - (a - k.val)) = b := by omega
  let σ := glDoubleCosetPerm h k
  let eCD := blockEquivCD hc hd
  let eAB := blockEquivAB h ha hb
  have hσ : ∀ x, σ (eAB x) = eCD (swapMidBlocks _ _ _ _ x) := fun x ↦
    glDoubleCosetPerm_apply h k x
  apply Units.ext
  have hconj : ((glDoubleCosetRep Fq h k)⁻¹ *
      upperBlockGL (glCast hc (upperBlockGL p.1.1 p.2.1 p.1.2.1))
        (mackeyUpperRight hc hd p.2.2.2.1 p.2.2.2.2.2 p.2.2.2.2.1)
        (glCast hd (upperBlockGL p.1.2.2.1 p.2.2.1 p.1.2.2.2)) *
      glDoubleCosetRep Fq h k).val =
      Matrix.reindex σ⁻¹ σ⁻¹
        (upperBlockGL (glCast hc (upperBlockGL p.1.1 p.2.1 p.1.2.1))
          (mackeyUpperRight hc hd p.2.2.2.1 p.2.2.2.2.2 p.2.2.2.2.1)
          (glCast hd (upperBlockGL p.1.2.2.1 p.2.2.1 p.1.2.2.2))).val :=
    glPerm_inv_conj_coe σ _
  rw [hconj]
  ext i j
  obtain ⟨x, rfl⟩ := eAB.surjective i
  obtain ⟨y, rfl⟩ := eAB.surjective j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.Perm.inv_def, Equiv.symm_symm,
    hσ x, hσ y, glCast_apply_coe]
  rcases x with (i₁ | i₃) | (i₂ | i₄) <;> rcases y with (j₁ | j₃) | (j₂ | j₄) <;>
    simp [eCD, eAB, blockEquivCD, blockEquivAB, swapMidBlocks, mackeyUpperRight,
      glCast_apply_coe, Matrix.reindex_apply]

private lemma glLeviProj_upperBlockGL {R : Type u} [CommRing R] {m n : ℕ}
    (uA : Matrix.GeneralLinearGroup (Fin m) R) (X : Matrix (Fin m) (Fin n) R)
    (uD : Matrix.GeneralLinearGroup (Fin n) R) (hp : upperBlockGL uA X uD ∈ glParabolic R m n) :
    glLeviProj R m n ⟨upperBlockGL uA X uD, hp⟩ = (uA, uD) :=
  Prod.ext (Units.ext <| by ext i j; exact upperBlockGL_coe_ul uA X uD i j)
    (Units.ext <| by ext i j; exact upperBlockGL_coe_lr uA X uD i j)

private noncomputable def mackeyBlockTupleToSubgroup (Fq : Type u) [CommRing Fq] {a b c d : ℕ}
    (h : a + b = c + d) (k : {k // k ∈ Finset.Icc (a - d) (min a c)})
    (p : MackeyParam Fq k.val (c - k.val) (a - k.val) (d - (a - k.val))) :
    TauCeti.mackeySubgroup (glDoubleCosetRep Fq h k)
      ((glParabolic Fq a b).map (glCast h).toMonoidHom)
      (glParabolic Fq c d) :=
  let hk := Finset.mem_Icc.mp k.property
  let hc : k.val + (c - k.val) = c := by omega
  let hd : (a - k.val) + (d - (a - k.val)) = d := by omega
  let ha : k.val + (a - k.val) = a := by omega
  let hb : (c - k.val) + (d - (a - k.val)) = b := by omega
  let uC := glCast hc (upperBlockGL p.1.1 p.2.1 p.1.2.1)
  let uD := glCast hd (upperBlockGL p.1.2.2.1 p.2.2.1 p.1.2.2.2)
  let xCD := mackeyUpperRight hc hd p.2.2.2.1 p.2.2.2.2.2 p.2.2.2.2.1
  let uA := glCast ha (upperBlockGL p.1.1 p.2.2.2.1 p.1.2.2.1)
  let uB := glCast hb (upperBlockGL p.1.2.1 p.2.2.2.2.1 p.1.2.2.2)
  let xAB := mackeyUpperRight ha hb p.2.1 p.2.2.2.2.2 p.2.2.1
  ⟨upperBlockGL uC xCD uD, TauCeti.mem_mackeySubgroup_iff.mpr
    ⟨fun i j ↦ upperBlockGL_coe_ll uC xCD uD i j, by
      rw [mackeyConj_upperBlockGL h k p]
      exact ⟨upperBlockGL uA xAB uB, fun i j ↦ upperBlockGL_coe_ll uA xAB uB i j, rfl⟩⟩⟩

private noncomputable def mackeyBlockTupleEquiv (Fq : Type u) [CommRing Fq] {a b c d : ℕ}
    (h : a + b = c + d) (k : {k // k ∈ Finset.Icc (a - d) (min a c)}) :
    MackeyParam Fq k.val (c - k.val) (a - k.val) (d - (a - k.val)) ≃
      TauCeti.mackeySubgroup (glDoubleCosetRep Fq h k)
        ((glParabolic Fq a b).map (glCast h).toMonoidHom)
        (glParabolic Fq c d) := by
  have hk := Finset.mem_Icc.mp k.property
  set hc : k.val + (c - k.val) = c := by omega
  set hd : (a - k.val) + (d - (a - k.val)) = d := by omega
  set ha : k.val + (a - k.val) = a := by omega
  set hb : (c - k.val) + (d - (a - k.val)) = b := by omega
  let σ := glDoubleCosetPerm h k
  let eCD := blockEquivCD hc hd
  let eAB := blockEquivAB h ha hb
  have hσ : ∀ x, σ (eAB x) = eCD (swapMidBlocks _ _ _ _ x) := fun x ↦
    glDoubleCosetPerm_apply h k x
  have hy_entry : ∀ (y : TauCeti.mackeySubgroup (glDoubleCosetRep Fq h k)
        ((glParabolic Fq a b).map (glCast h).toMonoidHom) (glParabolic Fq c d))
      (u : Fin (c - k.val) ⊕ Fin (d - (a - k.val))) (v : Fin k.val ⊕ Fin (a - k.val)),
      y.val.val (eCD (swapMidBlocks _ _ _ _ (Sum.inr u)))
        (eCD (swapMidBlocks _ _ _ _ (Sum.inl v))) = 0 := fun y u v ↦ by
    obtain ⟨z, hz, hzeq⟩ := (TauCeti.mem_mackeySubgroup_iff.mp y.property).2
    have hconj : ((glDoubleCosetRep Fq h k)⁻¹ * y.val * glDoubleCosetRep Fq h k).val =
        Matrix.reindex σ⁻¹ σ⁻¹ y.val.val :=
      glPerm_inv_conj_coe σ y.val
    have hzeq' : glCast h z = (glDoubleCosetRep Fq h k)⁻¹ * y.val * glDoubleCosetRep Fq h k := hzeq
    have hval := congrArg (fun M : Matrix.GeneralLinearGroup (Fin (c + d)) Fq ↦
      M.val (eAB (Sum.inr u)) (eAB (Sum.inl v))) hzeq'
    rw [glCast_apply_coe, hconj, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.Perm.inv_def, Equiv.symm_symm, hσ, hσ] at hval
    have hu_eq : Fin.cast h.symm (eAB (Sum.inr u)) =
        Fin.natAdd a ((finSumFinEquiv.trans (finCongr hb)) u) := by
      ext; simp [eAB, blockEquivAB]
    have hv_eq : Fin.cast h.symm (eAB (Sum.inl v)) =
        Fin.castAdd b ((finSumFinEquiv.trans (finCongr ha)) v) := by
      ext; simp [eAB, blockEquivAB]
    rw [hu_eq, hv_eq, mem_glParabolic_iff.mp hz] at hval
    exact hval.symm
  let invFun : TauCeti.mackeySubgroup (glDoubleCosetRep Fq h k)
        ((glParabolic Fq a b).map (glCast h).toMonoidHom) (glParabolic Fq c d) →
      MackeyParam Fq k.val (c - k.val) (a - k.val) (d - (a - k.val)) := fun y ↦
    let hyCD := (TauCeti.mem_mackeySubgroup_iff.mp y.property).1
    let projCD := glLeviProj Fq c d ⟨y.val, hyCD⟩
    let uC' := glCast hc.symm projCD.1
    let uD' := glCast hd.symm projCD.2
    have huC_mem : uC' ∈ glParabolic Fq k.val (c - k.val) := fun i₂ j₁ ↦ by
      simpa [uC', projCD, glCast_apply_coe, eCD, blockEquivCD, swapMidBlocks] using
        hy_entry y (Sum.inl i₂) (Sum.inl j₁)
    have huD_mem : uD' ∈ glParabolic Fq (a - k.val) (d - (a - k.val)) := fun i₄ j₃ ↦ by
      simpa [uD', projCD, glCast_apply_coe, eCD, blockEquivCD, swapMidBlocks] using
        hy_entry y (Sum.inr i₄) (Sum.inr j₃)
    let p₁₂ := glLeviProj Fq k.val (c - k.val) ⟨uC', huC_mem⟩
    let p₃₄ := glLeviProj Fq (a - k.val) (d - (a - k.val)) ⟨uD', huD_mem⟩
    let g₁₂ : Matrix (Fin k.val) (Fin (c - k.val)) Fq :=
      Matrix.of fun i₁ j₂ ↦ y.val.val (eCD (Sum.inl (Sum.inl i₁))) (eCD (Sum.inl (Sum.inr j₂)))
    let g₃₄ : Matrix (Fin (a - k.val)) (Fin (d - (a - k.val))) Fq :=
      Matrix.of fun i₃ j₄ ↦ y.val.val (eCD (Sum.inr (Sum.inl i₃))) (eCD (Sum.inr (Sum.inr j₄)))
    let g₁₃ : Matrix (Fin k.val) (Fin (a - k.val)) Fq :=
      Matrix.of fun i₁ j₃ ↦ y.val.val (eCD (Sum.inl (Sum.inl i₁))) (eCD (Sum.inr (Sum.inl j₃)))
    let g₂₄ : Matrix (Fin (c - k.val)) (Fin (d - (a - k.val))) Fq :=
      Matrix.of fun i₂ j₄ ↦ y.val.val (eCD (Sum.inl (Sum.inr i₂))) (eCD (Sum.inr (Sum.inr j₄)))
    let g₁₄ : Matrix (Fin k.val) (Fin (d - (a - k.val))) Fq :=
      Matrix.of fun i₁ j₄ ↦ y.val.val (eCD (Sum.inl (Sum.inl i₁))) (eCD (Sum.inr (Sum.inr j₄)))
    ((p₁₂.1, p₁₂.2, p₃₄.1, p₃₄.2), (g₁₂, g₃₄, g₁₃, g₂₄, g₁₄))
  refine ⟨mackeyBlockTupleToSubgroup Fq h k, invFun, fun p ↦ ?_, fun y ↦ ?_⟩
  · rcases p with ⟨⟨g₁₁, g₂₂, g₃₃, g₄₄⟩, ⟨g₁₂, g₃₄, g₁₃, g₂₄, g₁₄⟩⟩
    dsimp only [mackeyBlockTupleToSubgroup, invFun]
    ext <;> simp [eCD, blockEquivCD, mackeyUpperRight, glCast_apply_coe]
  · apply Subtype.ext; apply Units.ext; ext i j
    obtain ⟨x, rfl⟩ := eCD.surjective i; obtain ⟨z, rfl⟩ := eCD.surjective j
    have hyCD := (TauCeti.mem_mackeySubgroup_iff.mp y.property).1
    have h12 (i₁) (j₂) := hy_entry y (Sum.inl i₁) (Sum.inl j₂)
    have h34 (i₃) (j₄) := hy_entry y (Sum.inr i₃) (Sum.inr j₄)
    rcases x with (i₁ | i₂) | (i₃ | i₄) <;> rcases z with (j₁ | j₂) | (j₃ | j₄)
    · simp [mackeyBlockTupleToSubgroup, invFun, eCD, blockEquivCD, glCast_apply_coe]
    · simp [mackeyBlockTupleToSubgroup, invFun, eCD, blockEquivCD, glCast_apply_coe]
    · simp [mackeyBlockTupleToSubgroup, invFun, eCD, blockEquivCD, mackeyUpperRight]
    · simp [mackeyBlockTupleToSubgroup, invFun, eCD, blockEquivCD, mackeyUpperRight]
    · simpa [mackeyBlockTupleToSubgroup, invFun, eCD, blockEquivCD, glCast_apply_coe,
        swapMidBlocks] using (h12 i₂ j₁).symm
    · simp [mackeyBlockTupleToSubgroup, invFun, eCD, blockEquivCD, glCast_apply_coe]
    · simpa [mackeyBlockTupleToSubgroup, invFun, eCD, blockEquivCD, mackeyUpperRight,
        swapMidBlocks] using (hy_entry y (Sum.inl i₂) (Sum.inr j₃)).symm
    · simp [mackeyBlockTupleToSubgroup, invFun, eCD, blockEquivCD, mackeyUpperRight]
    · simpa [mackeyBlockTupleToSubgroup, eCD, blockEquivCD] using
        (hyCD (finSumFinEquiv.trans (finCongr hd) (Sum.inl i₃))
          (finSumFinEquiv.trans (finCongr hc) (Sum.inl j₁))).symm
    · simpa [mackeyBlockTupleToSubgroup, eCD, blockEquivCD] using
        (hyCD (finSumFinEquiv.trans (finCongr hd) (Sum.inl i₃))
          (finSumFinEquiv.trans (finCongr hc) (Sum.inr j₂))).symm
    · simp [mackeyBlockTupleToSubgroup, invFun, eCD, blockEquivCD, glCast_apply_coe]
    · simp [mackeyBlockTupleToSubgroup, invFun, eCD, blockEquivCD, glCast_apply_coe]
    · simpa [mackeyBlockTupleToSubgroup, eCD, blockEquivCD] using
        (hyCD (finSumFinEquiv.trans (finCongr hd) (Sum.inr i₄))
          (finSumFinEquiv.trans (finCongr hc) (Sum.inl j₁))).symm
    · simpa [mackeyBlockTupleToSubgroup, eCD, blockEquivCD] using
        (hyCD (finSumFinEquiv.trans (finCongr hd) (Sum.inr i₄))
          (finSumFinEquiv.trans (finCongr hc) (Sum.inr j₂))).symm
    · simpa [mackeyBlockTupleToSubgroup, invFun, eCD, blockEquivCD, glCast_apply_coe,
        swapMidBlocks] using (h34 i₄ j₃).symm
    · simp [mackeyBlockTupleToSubgroup, invFun, eCD, blockEquivCD, glCast_apply_coe]

private lemma card_mackeySubgroup_glDoubleCosetRep (Fq : Type u) [Field Fq] [Fintype Fq]
    {a b c d : ℕ} (h : a + b = c + d) (k : {k // k ∈ Finset.Icc (a - d) (min a c)}) :
    Nat.card (TauCeti.mackeySubgroup (glDoubleCosetRep Fq h k)
      ((glParabolic Fq a b).map (glCast h).toMonoidHom) (glParabolic Fq c d)) =
    Nat.card (Matrix.GeneralLinearGroup (Fin k.val) Fq) *
      Nat.card (Matrix.GeneralLinearGroup (Fin (c - k.val)) Fq) *
      Nat.card (Matrix.GeneralLinearGroup (Fin (a - k.val)) Fq) *
      Nat.card (Matrix.GeneralLinearGroup (Fin (d - (a - k.val))) Fq) *
      (Fintype.card Fq) ^
        (k.val * (c - k.val) + (a - k.val) * (d - (a - k.val)) +
          k.val * (a - k.val) + (c - k.val) * (d - (a - k.val)) +
          k.val * (d - (a - k.val))) := by
  have hmat : ∀ m n : ℕ, Nat.card (Matrix (Fin m) (Fin n) Fq) = (Fintype.card Fq) ^ (m * n) :=
    fun m n ↦ by
      rw [Nat.card_eq_fintype_card]; change Fintype.card (Fin m → Fin n → Fq) = _
      simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [← Nat.card_congr (mackeyBlockTupleEquiv Fq h k)]
  simp only [MackeyParam, Nat.card_prod, hmat, pow_add]; ring

private lemma finrank_hom_symm_fdRep {K : Type v} {G : Type*} [Field K] [CharZero K]
    [Group G] [Finite G] (X Y : FDRep K G) :
    Module.finrank K (X ⟶ Y) = Module.finrank K (Y ⟶ X) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := K)
  rw [← TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank,
    TauCeti.ClassFunction.characterPairing_symm,
    TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank]

private lemma char_outerTensor {K : Type v} [Field K] {G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂]
    (V₁ : FDRep K G₁) (V₂ : FDRep K G₂) (p : G₁ × G₂) :
    (outerTensor V₁ V₂).character p = V₁.character p.1 * V₂.character p.2 := by
  rw [FDRep.character_of, Representation.char_externalTensor, ← FDRep.character_ρ,
    ← FDRep.character_ρ]

private lemma sum_upperBlockGL_character (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {m n : ℕ}
    [Fintype (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin m) Fq)))]
    [Fintype (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq)))]
    (W : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (m + n)) Fq)))
    (uA : Matrix.GeneralLinearGroup (Fin m) Fq)
    (uD : Matrix.GeneralLinearGroup (Fin n) Fq) :
    ∑ X : Matrix (Fin m) (Fin n) Fq, W.repr.character (upperBlockGL uA X uD) =
      (Fintype.card Fq : K) ^ (m * n) *
        ∑ α : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin m) Fq)),
          ∑ β : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq)),
            (glMult Fq K α β W : K) * α.repr.character uA * β.repr.character uD := by
  classical
  let _ : Fintype (TauCeti.SimpleClasses (FDRep K
      (Matrix.GeneralLinearGroup (Fin m) Fq × Matrix.GeneralLinearGroup (Fin n) Fq))) :=
    @Fintype.ofFinite _ (finite_simpleClasses_fdRep K _)
  have hq : ((Fintype.card Fq : K) ^ (m * n)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hres := character_glParabolicRes Fq W.repr uA uD
  have hsum : ∑ X : Matrix (Fin m) (Fin n) Fq, W.repr.character (upperBlockGL uA X uD) =
      (Fintype.card Fq : K) ^ (m * n) * (glParabolicRes Fq W.repr).character (uA, uD) := by
    rw [hres, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  rw [hsum]; congr 1
  let R := glParabolicRes Fq W.repr
  have hR := congrFun (character_eq_sum_simpleClasses R) (uA, uD)
  rw [Finset.sum_apply, ← Fintype.sum_equiv (outerTensorSimpleEquiv K
      (Matrix.GeneralLinearGroup (Fin m) Fq) (Matrix.GeneralLinearGroup (Fin n) Fq)) _ _
      fun _ ↦ rfl, Fintype.sum_prod_type] at hR
  rw [hR]; refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rcases outerTensorSimpleEquiv_repr_iso (α, β) with ⟨eαβ⟩
  have hmul : Module.finrank K (R ⟶ (outerTensorSimpleEquiv K _ _ (α, β)).repr) =
      glMult Fq K α β W := by
    rw [finrank_hom_symm_fdRep, glMult_def, finrank_hom_glParabolicInd]
    exact LinearEquiv.finrank_eq
      { toFun := fun f ↦ eαβ.inv ≫ f
        map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun r f ↦ by simp only [Linear.comp_smul, RingHom.id_apply]
        invFun := fun g ↦ eαβ.hom ≫ g
        left_inv := fun _ ↦ by simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        right_inv := fun _ ↦ by simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] }
  rw [Pi.smul_apply, nsmul_eq_mul, hmul, congrFun (FDRep.char_iso eαβ) (uA, uD),
    char_outerTensor]; ring

private lemma upperBlockGL_inv {R : Type u} [CommRing R] {m n : ℕ}
    (uA : Matrix.GeneralLinearGroup (Fin m) R) (X : Matrix (Fin m) (Fin n) R)
    (uD : Matrix.GeneralLinearGroup (Fin n) R) :
    (upperBlockGL uA X uD)⁻¹ = upperBlockGL uA⁻¹ (-(uA⁻¹.val * X * uD⁻¹.val)) uD⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [upperBlockGL_mul, mul_inv_cancel, mul_inv_cancel, Matrix.mul_neg,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  change upperBlockGL 1 (-((uA.val * uA.inv) * X * uD.inv) + X * uD.inv) 1 = 1
  rw [uA.val_inv, Matrix.one_mul, neg_add_cancel, upperBlockGL_one]

private lemma sum_upperBlockGL_inv_character (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {m n : ℕ}
    [Fintype (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin m) Fq)))]
    [Fintype (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq)))]
    (W : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (m + n)) Fq)))
    (uA : Matrix.GeneralLinearGroup (Fin m) Fq)
    (uD : Matrix.GeneralLinearGroup (Fin n) Fq) :
    ∑ X : Matrix (Fin m) (Fin n) Fq, W.repr.character (upperBlockGL uA X uD)⁻¹ =
      (Fintype.card Fq : K) ^ (m * n) *
        ∑ α : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin m) Fq)),
          ∑ β : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq)),
            (glMult Fq K α β W : K) * α.repr.character uA⁻¹ * β.repr.character uD⁻¹ := by
  let eMat : Matrix (Fin m) (Fin n) Fq ≃ Matrix (Fin m) (Fin n) Fq :=
    { toFun := fun X ↦ -(uA⁻¹.val * X * uD⁻¹.val)
      invFun := fun Y ↦ -(uA.val * Y * uD.val)
      left_inv := fun X ↦ by
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        calc uA.val * (uA⁻¹.val * X * uD⁻¹.val) * uD.val
            = (uA.val * uA.inv) * X * (uD.inv * uD.val) := by simp only [Matrix.mul_assoc]; rfl
          _ = X := by rw [uA.val_inv, uD.inv_val, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun Y ↦ by
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        calc uA⁻¹.val * (uA.val * Y * uD.val) * uD⁻¹.val
            = (uA.inv * uA.val) * Y * (uD.val * uD.inv) := by simp only [Matrix.mul_assoc]; rfl
          _ = Y := by rw [uA.inv_val, uD.val_inv, Matrix.one_mul, Matrix.mul_one] }
  have hsum : ∑ X : Matrix (Fin m) (Fin n) Fq, W.repr.character (upperBlockGL uA X uD)⁻¹ =
      ∑ Y : Matrix (Fin m) (Fin n) Fq, W.repr.character (upperBlockGL uA⁻¹ Y uD⁻¹) :=
    Fintype.sum_equiv eMat _ _ fun X ↦ by rw [upperBlockGL_inv]; rfl
  rw [hsum, sum_upperBlockGL_character]

private lemma char_orthonormal_simpleClasses {K : Type v} {G : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [Group G] [Fintype G]
    [DecidableEq (TauCeti.SimpleClasses (FDRep K G))]
    (α β : TauCeti.SimpleClasses (FDRep K G)) :
    (Nat.card G : K)⁻¹ * ∑ g : G, α.repr.character g * β.repr.character g⁻¹ =
      if α = β then 1 else 0 := by
  classical
  let _ : Invertible (Nat.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [FDRep.char_orthonormal]
  by_cases h : α = β
  · subst h
    rw [ite_eq_left_iff.mpr fun hno ↦ absurd ⟨Iso.refl _⟩ hno,
      ite_eq_left_iff.mpr fun hno ↦ absurd rfl hno]
  · rw [ite_eq_right_iff.mpr fun hiso ↦ absurd
      ((TauCeti.SimpleClasses.eq_iff_nonempty_iso α β).mpr hiso) h,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq h]

private noncomputable def castParabolicProj {R : Type u} [CommRing R] {a b N : ℕ}
    (hN : a + b = N) :
    (glParabolic R a b).map (glCast hN).toMonoidHom →*
      Matrix.GeneralLinearGroup (Fin a) R × Matrix.GeneralLinearGroup (Fin b) R :=
  (glLeviProj R a b).comp
    { toFun := fun q ↦ ⟨glCast hN.symm q.val, by
        obtain ⟨z, hz, hzeq⟩ := q.property
        have hq : q.val = glCast hN z := hzeq.symm
        rw [hq, glCast_glCast, glCast_rfl]; exact hz⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.val y.val) }

private lemma castParabolicProj_apply {R : Type u} [CommRing R] {a b N : ℕ} (hN : a + b = N)
    (q : (glParabolic R a b).map (glCast hN).toMonoidHom)
    (hq : glCast hN.symm q.val ∈ glParabolic R a b) :
    castParabolicProj hN q = glLeviProj R a b ⟨glCast hN.symm q.val, hq⟩ := rfl

private lemma ofFDRep_res_glCast_glParabolicInd (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] {a b N : ℕ} (hN : a + b = N)
    (V₁ : FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq))
    (V₂ : FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)) :
    TauCeti.ClassFunction.ofFDRep
        ((Action.res (FGModuleCat K) (glCast hN.symm).toMonoidHom).obj
          (glParabolicInd Fq V₁ V₂)) =
      Subgroup.indClassFunction ((glParabolic Fq a b).map (glCast hN).toMonoidHom)
        (TauCeti.ClassFunction.ofFDRep
          ((Action.res (FGModuleCat K) (castParabolicProj hN)).obj (outerTensor V₁ V₂))) := by
  subst hN; classical
  let _ : Fintype (Matrix.GeneralLinearGroup (Fin (a + b)) Fq) := Fintype.ofFinite _
  refine Subtype.ext <| funext fun g ↦ ?_
  rw [TauCeti.ClassFunction.ofFDRep_apply, Subgroup.indClassFunction_apply,
    FDRep.character_actionRes]
  change (glParabolicInd Fq V₁ V₂).character (glCast (R := Fq) rfl g) = _
  rw [glCast_rfl, glParabolicInd_def, ← Subgroup.indClassFun_ofFDRep_character]
  have hS₁ : IsUnit (Nat.card (glParabolic Fq a b) : K) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hS₂ :
      IsUnit (Nat.card ((glParabolic Fq a b).map (glCast (R := Fq) rfl).toMonoidHom) : K) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let L₁ : FDRep K (glParabolic Fq a b) :=
    (Action.res (FGModuleCat K) (glLeviProj Fq a b)).obj (outerTensor V₁ V₂)
  let L₂ : FDRep K ((glParabolic Fq a b).map (glCast (R := Fq) rfl).toMonoidHom) :=
    (Action.res (FGModuleCat K) (castParabolicProj (R := Fq) rfl)).obj (outerTensor V₁ V₂)
  have hf₁ : L₁.character ∈ TauCeti.ClassFunction K (glParabolic Fq a b) :=
    TauCeti.ClassFunction.mem_iff.mpr (FDRep.char_conj L₁)
  have hf₂ : (TauCeti.ClassFunction.ofFDRep L₂).val ∈
      TauCeti.ClassFunction K ((glParabolic Fq a b).map (glCast (R := Fq) rfl).toMonoidHom) :=
    (TauCeti.ClassFunction.ofFDRep L₂).property
  change Subgroup.indClassFun (glParabolic Fq a b) L₁.character g =
    Subgroup.indClassFun ((glParabolic Fq a b).map (glCast (R := Fq) rfl).toMonoidHom)
      (TauCeti.ClassFunction.ofFDRep L₂).val g
  rw [Subgroup.indClassFun_eq_natCard_inv_mul_sum _ hS₁ hf₁ g,
    Subgroup.indClassFun_eq_natCard_inv_mul_sum _ hS₂ hf₂ g]
  have hsub_eq : (glParabolic Fq a b).map (glCast (R := Fq) rfl).toMonoidHom =
      glParabolic Fq a b := by ext x; simp [glCast_rfl]
  have hcard_eq : Nat.card ((glParabolic Fq a b).map (glCast (R := Fq) rfl).toMonoidHom) =
      Nat.card (glParabolic Fq a b) := by rw [hsub_eq]
  rw [hcard_eq]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x⁻¹ * g * x ∈ glParabolic Fq a b
  · have hx' : x⁻¹ * g * x ∈ (glParabolic Fq a b).map (glCast (R := Fq) rfl).toMonoidHom := by
      rwa [hsub_eq]
    rw [dite_eq_left hx, dite_eq_left hx', TauCeti.ClassFunction.ofFDRep_apply]
    simp only [L₁, L₂, FDRep.character_actionRes]; rfl
  · have hx' : x⁻¹ * g * x ∉ (glParabolic Fq a b).map (glCast (R := Fq) rfl).toMonoidHom := by
      rwa [hsub_eq]
    rw [dite_eq_right hx, dite_eq_right hx']

private lemma finrank_hom_res_glCast_symm {Fq : Type u} [Field Fq] {K : Type v} [Field K]
    {M N : ℕ} (hMN : M = N)
    (X : FDRep K (Matrix.GeneralLinearGroup (Fin M) Fq))
    (ω : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin N) Fq))) :
    Module.finrank K
        (((Action.res (FGModuleCat K) (glCast hMN.symm).toMonoidHom).obj X) ⟶ ω.repr) =
      Module.finrank K (X ⟶ (hMN.symm ▸ ω).repr) := by
  subst hMN
  have hid : (Action.res (FGModuleCat K) (glCast (R := Fq) rfl).toMonoidHom).obj X = X := by
    cases X; rfl
  rw [hid]

private lemma simpleClasses_cast_character {Fq : Type u} [Field Fq] {K : Type v} [Field K]
    {m n : ℕ} (hmn : m = n)
    (χ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin m) Fq)))
    (g : Matrix.GeneralLinearGroup (Fin n) Fq) :
    χ.repr.character (glCast hmn.symm g) = (hmn ▸ χ).repr.character g := by
  subst hmn; rfl

end MackeyIntersectionAndCharacters

/-! ### Mackey–Hopf compatibility theorem and the PSH-algebra of $\mathrm{GL}_n(\mathbb{F}_q)$ -/

section HopfAxiomAndPSHAlgebra

private lemma sum_four_factor_prod {K : Type*} [CommRing K]
    {G₁ G₂ G₃ G₄ : Type*} [Fintype G₁] [Fintype G₂] [Fintype G₃] [Fintype G₄]
    (F₁ : G₁ → K) (F₂ : G₂ → K) (F₃ : G₃ → K) (F₄ : G₄ → K) :
    ∑ g₁ : G₁, ∑ g₂ : G₂, ∑ g₃ : G₃, ∑ g₄ : G₄, F₁ g₁ * F₂ g₂ * F₃ g₃ * F₄ g₄ =
      (∑ g₁ : G₁, F₁ g₁) * (∑ g₂ : G₂, F₂ g₂) * (∑ g₃ : G₃, F₃ g₃) * (∑ g₄ : G₄, F₄ g₄) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

private lemma sum_char_orthog_pair_fun {K : Type v} {G : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [Group G] [Fintype G] [Fintype (TauCeti.SimpleClasses (FDRep K G))]
    (A B : TauCeti.SimpleClasses (FDRep K G) → K) :
    (Nat.card G : K)⁻¹ *
        ∑ g : G,
          (∑ α : TauCeti.SimpleClasses (FDRep K G), A α * α.repr.character g) *
          (∑ β : TauCeti.SimpleClasses (FDRep K G), B β * β.repr.character g⁻¹) =
      ∑ α : TauCeti.SimpleClasses (FDRep K G), A α * B α := by
  classical
  have hexpand : ∀ g : G,
      (∑ α : TauCeti.SimpleClasses (FDRep K G), A α * α.repr.character g) *
      (∑ β : TauCeti.SimpleClasses (FDRep K G), B β * β.repr.character g⁻¹) =
      ∑ α, ∑ β, (A α * B β) * (α.repr.character g * β.repr.character g⁻¹) := fun g ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  simp_rw [hexpand]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_eq_single α]
  · rw [← Finset.mul_sum, mul_left_comm, char_orthonormal_simpleClasses α α, ite_eq_left rfl,
      mul_one]
  · intro β _ hβα
    rw [← Finset.mul_sum, mul_left_comm, char_orthonormal_simpleClasses α β,
      ite_eq_right hβα.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ α) h

private lemma four_group_char_orthog {K : Type v} {G₁ G₂ G₃ G₄ : Type*}
    [Field K] [CharZero K] [IsAlgClosed K] [Group G₁] [Group G₂] [Group G₃] [Group G₄]
    [Fintype G₁] [Fintype G₂] [Fintype G₃] [Fintype G₄]
    [Fintype (TauCeti.SimpleClasses (FDRep K G₁))] [Fintype (TauCeti.SimpleClasses (FDRep K G₂))]
    [Fintype (TauCeti.SimpleClasses (FDRep K G₃))] [Fintype (TauCeti.SimpleClasses (FDRep K G₄))]
    (c₁ : TauCeti.SimpleClasses (FDRep K G₁) → TauCeti.SimpleClasses (FDRep K G₂) → K)
    (c₂ : TauCeti.SimpleClasses (FDRep K G₃) → TauCeti.SimpleClasses (FDRep K G₄) → K)
    (c₃ : TauCeti.SimpleClasses (FDRep K G₁) → TauCeti.SimpleClasses (FDRep K G₃) → K)
    (c₄ : TauCeti.SimpleClasses (FDRep K G₂) → TauCeti.SimpleClasses (FDRep K G₄) → K) :
    (Nat.card G₁ : K)⁻¹ * (Nat.card G₂ : K)⁻¹ * (Nat.card G₃ : K)⁻¹ * (Nat.card G₄ : K)⁻¹ *
      ∑ g₁ : G₁, ∑ g₂ : G₂, ∑ g₃ : G₃, ∑ g₄ : G₄,
        (∑ α₁, ∑ α₂, c₁ α₁ α₂ * α₁.repr.character g₁ * α₂.repr.character g₂) *
        (∑ α₃, ∑ α₄, c₂ α₃ α₄ * α₃.repr.character g₃ * α₄.repr.character g₄) *
        (∑ β₁, ∑ β₃, c₃ β₁ β₃ * β₁.repr.character g₁⁻¹ * β₃.repr.character g₃⁻¹) *
        (∑ β₂, ∑ β₄, c₄ β₂ β₄ * β₂.repr.character g₂⁻¹ * β₄.repr.character g₄⁻¹) =
      ∑ α₁, ∑ α₂, ∑ α₃, ∑ α₄, c₁ α₁ α₂ * c₂ α₃ α₄ * c₃ α₁ α₃ * c₄ α₂ α₄ := by
  let P₁₂ (g₁ : G₁) (g₂ : G₂) := ∑ α₁, ∑ α₂, c₁ α₁ α₂ * α₁.repr.character g₁ * α₂.repr.character g₂
  let P₃₄ (g₃ : G₃) (g₄ : G₄) := ∑ α₃, ∑ α₄, c₂ α₃ α₄ * α₃.repr.character g₃ * α₄.repr.character g₄
  let Q₁₃ (g₁ : G₁) (g₃ : G₃) :=
    ∑ β₁, ∑ β₃, c₃ β₁ β₃ * β₁.repr.character g₁⁻¹ * β₃.repr.character g₃⁻¹
  let Q₂₄ (g₂ : G₂) (g₄ : G₄) :=
    ∑ β₂, ∑ β₄, c₄ β₂ β₄ * β₂.repr.character g₂⁻¹ * β₄.repr.character g₄⁻¹
  have h1 (g₂ : G₂) (g₃ : G₃) : (Nat.card G₁ : K)⁻¹ * ∑ g₁ : G₁, P₁₂ g₁ g₂ * Q₁₃ g₁ g₃ =
      ∑ α₁, (∑ α₂, c₁ α₁ α₂ * α₂.repr.character g₂) *
        (∑ β₃, c₃ α₁ β₃ * β₃.repr.character g₃⁻¹) := by
    have hA (g₁ : G₁) :
        P₁₂ g₁ g₂ = ∑ α₁, (∑ α₂, c₁ α₁ α₂ * α₂.repr.character g₂) * α₁.repr.character g₁ :=
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hB (g₁ : G₁) :
        Q₁₃ g₁ g₃ = ∑ β₁, (∑ β₃, c₃ β₁ β₃ * β₃.repr.character g₃⁻¹) * β₁.repr.character g₁⁻¹ :=
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hA, hB]; exact sum_char_orthog_pair_fun _ _
  have h2 α₁ (g₄ : G₄) :
      (Nat.card G₂ : K)⁻¹ * ∑ g₂ : G₂, (∑ α₂, c₁ α₁ α₂ * α₂.repr.character g₂) * Q₂₄ g₂ g₄ =
      ∑ α₂, c₁ α₁ α₂ * (∑ β₄, c₄ α₂ β₄ * β₄.repr.character g₄⁻¹) := by
    have hB (g₂ : G₂) :
        Q₂₄ g₂ g₄ = ∑ β₂, (∑ β₄, c₄ β₂ β₄ * β₄.repr.character g₄⁻¹) * β₂.repr.character g₂⁻¹ :=
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hB]; exact sum_char_orthog_pair_fun _ _
  have h3 α₁ (g₄ : G₄) :
      (Nat.card G₃ : K)⁻¹ * ∑ g₃ : G₃, P₃₄ g₃ g₄ * (∑ β₃, c₃ α₁ β₃ * β₃.repr.character g₃⁻¹) =
      ∑ α₃, (∑ α₄, c₂ α₃ α₄ * α₄.repr.character g₄) * c₃ α₁ α₃ := by
    have hA (g₃ : G₃) :
        P₃₄ g₃ g₄ = ∑ α₃, (∑ α₄, c₂ α₃ α₄ * α₄.repr.character g₄) * α₃.repr.character g₃ :=
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hA]; exact sum_char_orthog_pair_fun _ _
  let F₂ α₁ (g₂ : G₂) (g₄ : G₄) := (∑ α₂, c₁ α₁ α₂ * α₂.repr.character g₂) * Q₂₄ g₂ g₄
  let F₃ α₁ (g₃ : G₃) (g₄ : G₄) := P₃₄ g₃ g₄ * (∑ β₃, c₃ α₁ β₃ * β₃.repr.character g₃⁻¹)
  calc (Nat.card G₁ : K)⁻¹ * (Nat.card G₂ : K)⁻¹ * (Nat.card G₃ : K)⁻¹ * (Nat.card G₄ : K)⁻¹ *
        ∑ g₁, ∑ g₂, ∑ g₃, ∑ g₄, P₁₂ g₁ g₂ * P₃₄ g₃ g₄ * Q₁₃ g₁ g₃ * Q₂₄ g₂ g₄
      = (Nat.card G₂ : K)⁻¹ * (Nat.card G₃ : K)⁻¹ * (Nat.card G₄ : K)⁻¹ *
          ∑ g₂, ∑ g₃, ∑ g₄, ∑ α₁, F₂ α₁ g₂ g₄ * F₃ α₁ g₃ g₄ := by
        rw [show (Nat.card G₁ : K)⁻¹ * (Nat.card G₂ : K)⁻¹ * (Nat.card G₃ : K)⁻¹ *
            (Nat.card G₄ : K)⁻¹ = (Nat.card G₂ : K)⁻¹ * (Nat.card G₃ : K)⁻¹ *
            (Nat.card G₄ : K)⁻¹ * (Nat.card G₁ : K)⁻¹ by ring, mul_assoc]
        congr 1
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun g₃ _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun g₄ _ ↦ ?_
        have hfac : ∑ g₁ : G₁, P₁₂ g₁ g₂ * P₃₄ g₃ g₄ * Q₁₃ g₁ g₃ * Q₂₄ g₂ g₄ =
            (∑ g₁ : G₁, P₁₂ g₁ g₂ * Q₁₃ g₁ g₃) * (P₃₄ g₃ g₄ * Q₂₄ g₂ g₄) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hfac, ← mul_assoc, h1 g₂ g₃, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [F₂, F₃]; ring
    _ = ∑ α₁, (Nat.card G₄ : K)⁻¹ * ∑ g₄ : G₄,
          ((Nat.card G₂ : K)⁻¹ * ∑ g₂ : G₂, F₂ α₁ g₂ g₄) *
          ((Nat.card G₃ : K)⁻¹ * ∑ g₃ : G₃, F₃ α₁ g₃ g₄) := by
        have hperm : ∑ g₂, ∑ g₃, ∑ g₄, ∑ α₁, F₂ α₁ g₂ g₄ * F₃ α₁ g₃ g₄ =
            ∑ α₁, ∑ g₄, (∑ g₂, F₂ α₁ g₂ g₄) * (∑ g₃, F₃ α₁ g₃ g₄) := by
          trans ∑ g₂, ∑ α₁, ∑ g₄, ∑ g₃, F₂ α₁ g₂ g₄ * F₃ α₁ g₃ g₄
          · refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
            trans ∑ g₃, ∑ α₁, ∑ g₄, F₂ α₁ g₂ g₄ * F₃ α₁ g₃ g₄
            · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g₄ _ ↦ ?_
            simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
        rw [hperm, Finset.mul_sum]; refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
        rw [Finset.mul_sum]; symm; rw [Finset.mul_sum]; symm
        exact Finset.sum_congr rfl fun g₄ _ ↦ by ring
    _ = ∑ α₁, (Nat.card G₄ : K)⁻¹ * ∑ g₄ : G₄,
          (∑ α₂, c₁ α₁ α₂ * ∑ β₄, c₄ α₂ β₄ * β₄.repr.character g₄⁻¹) *
          (∑ α₃, (∑ α₄, c₂ α₃ α₄ * α₄.repr.character g₄) * c₃ α₁ α₃) :=
        Finset.sum_congr rfl fun α₁ _ ↦ congrArg ((Nat.card G₄ : K)⁻¹ * ·) <|
          Finset.sum_congr rfl fun g₄ _ ↦ by rw [h2 α₁ g₄, h3 α₁ g₄]
    _ = ∑ α₁, ∑ α₂, ∑ α₃, ∑ α₄, c₁ α₁ α₂ * c₂ α₃ α₄ * c₃ α₁ α₃ * c₄ α₂ α₄ := by
        refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
        have hfac4 (g₄ : G₄) :
            (∑ α₂, c₁ α₁ α₂ * ∑ β₄, c₄ α₂ β₄ * β₄.repr.character g₄⁻¹) *
            (∑ α₃, (∑ α₄, c₂ α₃ α₄ * α₄.repr.character g₄) * c₃ α₁ α₃) =
            ∑ α₂, ∑ α₃, (c₁ α₁ α₂ * c₃ α₁ α₃) *
              ((∑ α₄, c₂ α₃ α₄ * α₄.repr.character g₄) *
               (∑ β₄, c₄ α₂ β₄ * β₄.repr.character g₄⁻¹)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α₃ _ ↦ by ring
        simp_rw [hfac4]
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun α₃ _ ↦ ?_
        rw [← Finset.mul_sum, mul_left_comm,
          sum_char_orthog_pair_fun (fun α₄ ↦ c₂ α₃ α₄) (fun β₄ ↦ c₄ α₂ β₄), Finset.mul_sum]
        exact Finset.sum_congr rfl fun α₄ _ ↦ by ring

/-- **Mackey–Hopf compatibility theorem for $\mathrm{GL}_n(\mathbb{F}_q)$**: Harish-Chandra
parabolic induction multiplicities `glMult` satisfy Zelevinsky's Hopf compatibility identity. -/
theorem glMult_hopf (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    [∀ n, Fintype (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq)))]
    {a b c d : ℕ} (h : a + b = c + d)
    (χ₁ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin c) Fq)))
    (χ₂ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin d) Fq)))
    (ψ₁ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
    (ψ₂ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))) :
    ∑ ω : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (c + d)) Fq)),
        glMult Fq K χ₁ χ₂ ω * glMult Fq K ψ₁ ψ₂ (h.symm ▸ ω) =
      ∑ k ∈ (Finset.Icc (a - d) (min a c)).attach,
        ∑ α₁ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin k.val) Fq)),
        ∑ α₂ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (c - k.val)) Fq)),
        ∑ α₃ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (a - k.val)) Fq)),
        ∑ α₄ : TauCeti.SimpleClasses
            (FDRep K (Matrix.GeneralLinearGroup (Fin (d - (a - k.val))) Fq)),
          glMult Fq K α₁ α₂ ((by have := Finset.mem_Icc.mp k.property; omega :
            c = k.val + (c - k.val)) ▸ χ₁) *
          glMult Fq K α₃ α₄ ((by have := Finset.mem_Icc.mp k.property; omega :
            d = (a - k.val) + (d - (a - k.val))) ▸ χ₂) *
          glMult Fq K α₁ α₃ ((by have := Finset.mem_Icc.mp k.property; omega :
            a = k.val + (a - k.val)) ▸ ψ₁) *
          glMult Fq K α₂ α₄ ((by have := Finset.mem_Icc.mp k.property; omega :
            b = (c - k.val) + (d - (a - k.val))) ▸ ψ₂) := by
  classical
  let _ (n : ℕ) : Fintype (Matrix.GeneralLinearGroup (Fin n) Fq) := Fintype.ofFinite _
  let Iχ := glParabolicInd Fq χ₁.repr χ₂.repr
  let Iψ := glParabolicInd Fq ψ₁.repr ψ₂.repr
  let Iψ' : FDRep K (Matrix.GeneralLinearGroup (Fin (c + d)) Fq) :=
    (Action.res (FGModuleCat K) (glCast h.symm).toMonoidHom).obj Iψ
  apply Nat.cast_injective (R := K)
  have hLHS :
      ((∑ ω : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (c + d)) Fq)),
          glMult Fq K χ₁ χ₂ ω * glMult Fq K ψ₁ ψ₂ (h.symm ▸ ω) : ℕ) : K) =
        TauCeti.ClassFunction.characterPairing
          (TauCeti.ClassFunction.ofFDRep Iχ) (TauCeti.ClassFunction.ofFDRep Iψ') := by
    let _ : Invertible (Nat.card (Matrix.GeneralLinearGroup (Fin (c + d)) Fq) : K) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have hIχ_cf : TauCeti.ClassFunction.ofFDRep Iχ =
        ∑ ω : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (c + d)) Fq)),
          glMult Fq K χ₁ χ₂ ω • TauCeti.ClassFunction.ofFDRep ω.repr :=
      Subtype.ext <| funext fun g ↦ by
        rw [TauCeti.ClassFunction.ofFDRep_apply, character_eq_sum_simpleClasses Iχ,
          Finset.sum_apply]
        simp [glMult_def, TauCeti.ClassFunction.ofFDRep_apply, Iχ]
    rw [hIχ_cf, map_sum]
    simp only [LinearMap.sum_apply, LinearMap.map_smul_of_tower, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [LinearMap.smul_apply, TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank,
      finrank_hom_res_glCast_symm h Iψ, ← glMult_def, nsmul_eq_mul]
  rw [hLHS]
  let Lχ : FDRep K (glParabolic Fq c d) :=
    (Action.res (FGModuleCat K) (glLeviProj Fq c d)).obj (outerTensor χ₁.repr χ₂.repr)
  let Pψ' : Subgroup (Matrix.GeneralLinearGroup (Fin (c + d)) Fq) :=
    (glParabolic Fq a b).map (glCast h).toMonoidHom
  let Lψ' : FDRep K Pψ' :=
    (Action.res (FGModuleCat K) (castParabolicProj h)).obj (outerTensor ψ₁.repr ψ₂.repr)
  have hIχ_ind : TauCeti.ClassFunction.ofFDRep Iχ =
      Subgroup.indClassFunction (glParabolic Fq c d) (TauCeti.ClassFunction.ofFDRep Lχ) :=
    Subtype.ext <| funext fun g ↦ by
      rw [TauCeti.ClassFunction.ofFDRep_apply, Subgroup.indClassFunction_apply]
      change (glParabolicInd Fq χ₁.repr χ₂.repr).character g =
        (glParabolic Fq c d).indClassFun (TauCeti.ClassFunction.ofFDRep Lχ).val g
      have hLχ_coe : (TauCeti.ClassFunction.ofFDRep Lχ).val = Lχ.character :=
        funext fun s ↦ TauCeti.ClassFunction.ofFDRep_apply Lχ s
      rw [hLχ_coe, glParabolicInd_def, Subgroup.indClassFun_ofFDRep_character]
  have hIψ_ind : TauCeti.ClassFunction.ofFDRep Iψ' =
      Subgroup.indClassFunction Pψ' (TauCeti.ClassFunction.ofFDRep Lψ') :=
    ofFDRep_res_glCast_glParabolicInd Fq K h ψ₁.repr ψ₂.repr
  have hG : IsUnit (Nat.card (Matrix.GeneralLinearGroup (Fin (c + d)) Fq) : K) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ (k : {k // k ∈ Finset.Icc (a - d) (min a c)}) :
      Fintype (TauCeti.mackeySubgroup (glDoubleCosetRep Fq h k) Pψ' (glParabolic Fq c d)) :=
    Fintype.ofFinite _
  rw [hIχ_ind, hIψ_ind,
    characterPairing_indClassFunction_mackey_of_equiv hG (glDoubleCosetRep Fq h)
      (glDoubleCosetEquiv Fq h) (fun k ↦ glDoubleCosetEquiv_apply Fq h k)]
  have huniv_attach :
      (Finset.univ : Finset {k // k ∈ Finset.Icc (a - d) (min a c)}) =
        (Finset.Icc (a - d) (min a c)).attach := by ext; simp
  rw [huniv_attach, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := Finset.mem_Icc.mp k.property
  set hc : c = k.val + (c - k.val) := by omega
  set hd : d = (a - k.val) + (d - (a - k.val)) := by omega
  set ha : a = k.val + (a - k.val) := by omega
  set hb : b = (c - k.val) + (d - (a - k.val)) := by omega
  set χ₁' := hc ▸ χ₁; set χ₂' := hd ▸ χ₂; set ψ₁' := ha ▸ ψ₁; set ψ₂' := hb ▸ ψ₂
  let exp : ℕ := k.val * (c - k.val) + (a - k.val) * (d - (a - k.val)) +
    k.val * (a - k.val) + (c - k.val) * (d - (a - k.val)) + k.val * (d - (a - k.val))
  rw [card_mackeySubgroup_glDoubleCosetRep Fq h k,
    ← Fintype.sum_equiv (mackeyBlockTupleEquiv Fq h k) _ _ fun _ ↦ rfl]
  have hterm : ∀ p : MackeyParam Fq k.val (c - k.val) (a - k.val) (d - (a - k.val)),
      (let y := mackeyBlockTupleEquiv Fq h k p
       (TauCeti.ClassFunction.ofFDRep Lχ).val
          ⟨y.val, (TauCeti.mem_mackeySubgroup_iff.mp y.property).1⟩ *
        (TauCeti.ClassFunction.ofFDRep Lψ').val
          ⟨(glDoubleCosetRep Fq h k)⁻¹ * y.val * glDoubleCosetRep Fq h k,
            (TauCeti.mem_mackeySubgroup_iff.mp y.property).2⟩⁻¹) =
      χ₁'.repr.character (upperBlockGL p.1.1 p.2.1 p.1.2.1) *
        χ₂'.repr.character (upperBlockGL p.1.2.2.1 p.2.2.1 p.1.2.2.2) *
        ψ₁'.repr.character (upperBlockGL p.1.1 p.2.2.2.1 p.1.2.2.1)⁻¹ *
        ψ₂'.repr.character (upperBlockGL p.1.2.1 p.2.2.2.2.1 p.1.2.2.2)⁻¹ := fun p ↦ by
    dsimp only [mackeyBlockTupleEquiv, Equiv.coe_fn_mk, mackeyBlockTupleToSubgroup]
    rw [TauCeti.ClassFunction.ofFDRep_apply, TauCeti.ClassFunction.ofFDRep_apply,
      FDRep.character_actionRes, FDRep.character_actionRes, glLeviProj_upperBlockGL,
      char_outerTensor, map_inv]
    let uC := glCast hc.symm (upperBlockGL p.1.1 p.2.1 p.1.2.1)
    let uD := glCast hd.symm (upperBlockGL p.1.2.2.1 p.2.2.1 p.1.2.2.2)
    let xCD := mackeyUpperRight hc.symm hd.symm p.2.2.2.1 p.2.2.2.2.2 p.2.2.2.2.1
    let uA := glCast ha.symm (upperBlockGL p.1.1 p.2.2.2.1 p.1.2.2.1)
    let uB := glCast hb.symm (upperBlockGL p.1.2.1 p.2.2.2.2.1 p.1.2.2.2)
    let xAB := mackeyUpperRight ha.symm hb.symm p.2.1 p.2.2.2.2.2 p.2.2.1
    have hcast_conj : glCast h.symm
        ((glDoubleCosetRep Fq h k)⁻¹ * upperBlockGL uC xCD uD * glDoubleCosetRep Fq h k) =
        upperBlockGL uA xAB uB := by
      rw [mackeyConj_upperBlockGL h k p, glCast_glCast, glCast_rfl]
    let elPψ' : Pψ' :=
      ⟨(glDoubleCosetRep Fq h k)⁻¹ * upperBlockGL uC xCD uD * glDoubleCosetRep Fq h k,
        (TauCeti.mem_mackeySubgroup_iff.mp (mackeyBlockTupleToSubgroup Fq h k p).property).2⟩
    have hmem_ab : glCast h.symm elPψ'.val ∈ glParabolic Fq a b := by
      rw [hcast_conj]; exact fun i j ↦ upperBlockGL_coe_ll _ _ _ i j
    have hproj_ab : castParabolicProj h elPψ' = (uA, uB) := by
      rw [castParabolicProj_apply h elPψ' hmem_ab]
      have hsub : (⟨glCast h.symm elPψ'.val, hmem_ab⟩ : glParabolic Fq a b) =
          ⟨upperBlockGL uA xAB uB, fun i j ↦ upperBlockGL_coe_ll _ _ _ i j⟩ :=
        Subtype.ext hcast_conj
      exact (congrArg (glLeviProj Fq a b) hsub).trans (glLeviProj_upperBlockGL _ _ _ _)
    change (χ₁.repr.character uC * χ₂.repr.character uD) *
        (outerTensor ψ₁.repr ψ₂.repr).character (castParabolicProj h elPψ')⁻¹ = _
    rw [hproj_ab, Prod.inv_mk, char_outerTensor, ← map_inv, ← map_inv,
      simpleClasses_cast_character hc χ₁, simpleClasses_cast_character hd χ₂,
      simpleClasses_cast_character ha ψ₁, simpleClasses_cast_character hb ψ₂]
    ring
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p]
  simp only [MackeyParam, Fintype.sum_prod_type]
  have hsum_unip (g₁₁ g₂₂ g₃₃ g₄₄) :
      ∑ g₁₂ : Matrix (Fin k.val) (Fin (c - k.val)) Fq,
        ∑ g₃₄ : Matrix (Fin (a - k.val)) (Fin (d - (a - k.val))) Fq,
          ∑ g₁₃ : Matrix (Fin k.val) (Fin (a - k.val)) Fq,
            ∑ g₂₄ : Matrix (Fin (c - k.val)) (Fin (d - (a - k.val))) Fq,
              ∑ _g₁₄ : Matrix (Fin k.val) (Fin (d - (a - k.val))) Fq,
                χ₁'.repr.character (upperBlockGL g₁₁ g₁₂ g₂₂) *
                  χ₂'.repr.character (upperBlockGL g₃₃ g₃₄ g₄₄) *
                  ψ₁'.repr.character (upperBlockGL g₁₁ g₁₃ g₃₃)⁻¹ *
                  ψ₂'.repr.character (upperBlockGL g₂₂ g₂₄ g₄₄)⁻¹ =
      (Fintype.card Fq : K) ^ exp *
        ((∑ α₁, ∑ α₂, (glMult Fq K α₁ α₂ χ₁' : K) * α₁.repr.character g₁₁ *
            α₂.repr.character g₂₂) *
         (∑ α₃, ∑ α₄, (glMult Fq K α₃ α₄ χ₂' : K) * α₃.repr.character g₃₃ *
            α₄.repr.character g₄₄) *
         (∑ β₁, ∑ β₃, (glMult Fq K β₁ β₃ ψ₁' : K) * β₁.repr.character g₁₁⁻¹ *
            β₃.repr.character g₃₃⁻¹) *
         (∑ β₂, ∑ β₄, (glMult Fq K β₂ β₄ ψ₂' : K) * β₂.repr.character g₂₂⁻¹ *
            β₄.repr.character g₄₄⁻¹)) := by
    have hcard14 : (Fintype.card (Matrix (Fin k.val) (Fin (d - (a - k.val))) Fq) : K) =
        (Fintype.card Fq : K) ^ (k.val * (d - (a - k.val))) := by
      change (Fintype.card (Fin k.val → Fin (d - (a - k.val)) → Fq) : K) = _
      simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm, Nat.cast_pow]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard14, ← Finset.mul_sum]
    have hpull1 :
        ∑ g₁₂, ∑ g₃₄, ∑ g₁₃, χ₁'.repr.character (upperBlockGL g₁₁ g₁₂ g₂₂) *
            χ₂'.repr.character (upperBlockGL g₃₃ g₃₄ g₄₄) *
            ψ₁'.repr.character (upperBlockGL g₁₁ g₁₃ g₃₃)⁻¹ *
            ∑ g₂₄, ψ₂'.repr.character (upperBlockGL g₂₂ g₂₄ g₄₄)⁻¹ =
        (∑ g₁₂, χ₁'.repr.character (upperBlockGL g₁₁ g₁₂ g₂₂)) *
          (∑ g₃₄, χ₂'.repr.character (upperBlockGL g₃₃ g₃₄ g₄₄)) *
          (∑ g₁₃, ψ₁'.repr.character (upperBlockGL g₁₁ g₁₃ g₃₃)⁻¹) *
          (∑ g₂₄, ψ₂'.repr.character (upperBlockGL g₂₂ g₂₄ g₄₄)⁻¹) := by
      rw [← sum_four_factor_prod]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [hpull1, sum_upperBlockGL_character Fq K χ₁' g₁₁ g₂₂,
      sum_upperBlockGL_character Fq K χ₂' g₃₃ g₄₄,
      sum_upperBlockGL_inv_character Fq K ψ₁' g₁₁ g₃₃,
      sum_upperBlockGL_inv_character Fq K ψ₂' g₂₂ g₄₄]
    dsimp only [exp]; simp only [pow_add]; ring
  simp_rw [hsum_unip, ← Finset.mul_sum]
  have hpow_ne : ((Fintype.card Fq : K) ^ exp) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hcancel_q :
      ((Nat.card (Matrix.GeneralLinearGroup (Fin k.val) Fq) *
        Nat.card (Matrix.GeneralLinearGroup (Fin (c - k.val)) Fq) *
        Nat.card (Matrix.GeneralLinearGroup (Fin (a - k.val)) Fq) *
        Nat.card (Matrix.GeneralLinearGroup (Fin (d - (a - k.val))) Fq) *
        Fintype.card Fq ^ exp : ℕ) : K)⁻¹ * ((Fintype.card Fq : K) ^ exp) =
      (Nat.card (Matrix.GeneralLinearGroup (Fin k.val) Fq) : K)⁻¹ *
        (Nat.card (Matrix.GeneralLinearGroup (Fin (c - k.val)) Fq) : K)⁻¹ *
        (Nat.card (Matrix.GeneralLinearGroup (Fin (a - k.val)) Fq) : K)⁻¹ *
        (Nat.card (Matrix.GeneralLinearGroup (Fin (d - (a - k.val))) Fq) : K)⁻¹ := by
    push_cast; rw [mul_inv, mul_assoc, inv_mul_cancel₀ hpow_ne, mul_one, mul_inv, mul_inv, mul_inv]
  rw [← mul_assoc, hcancel_q]
  convert four_group_char_orthog (fun α₁ α₂ ↦ (glMult Fq K α₁ α₂ χ₁' : K))
    (fun α₃ α₄ ↦ (glMult Fq K α₃ α₄ χ₂' : K)) (fun β₁ β₃ ↦ (glMult Fq K β₁ β₃ ψ₁' : K))
    (fun β₂ β₄ ↦ (glMult Fq K β₂ β₄ ψ₂' : K))
  push_cast; rfl

/-- The positive self-adjoint Hopf algebra `glPSHAlgebra Fq K` of finite general linear groups
$\bigoplus_{n \ge 0} \mathbb{Z}\,\mathrm{Irr}_K(\mathrm{GL}_n(\mathbb{F}_q))$ over a finite field
`Fq` and an algebraically closed field `K` of characteristic zero. -/
@[expose]
noncomputable def glPSHAlgebra (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] : PSHAlgebra :=
  let _ : ∀ n, Fintype (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq))) :=
    fun _ ↦ @Fintype.ofFinite _ (finite_simpleClasses_fdRep K _)
  let _ : ∀ n,
      DecidableEq (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq))) :=
    fun _ ↦ Classical.decEq _
  { Ω := fun n ↦ TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq))
    unit := glUnit Fq K
    unique_zero := unique_glZero Fq K
    mult := glMult Fq K
    mult_unit_left := glMult_unit_left Fq K
    mult_comm := glMult_comm Fq K
    mult_assoc := glMult_assoc Fq K
    hopf_axiom := fun h χ₁ χ₂ ψ₁ ψ₂ ↦ glMult_hopf Fq K h χ₁ χ₂ ψ₁ ψ₂ }

@[simp, grind =]
theorem glPSHAlgebra_Ω (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ) :
    (glPSHAlgebra Fq K).Ω n =
      TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq)) :=
  rfl

@[simp, grind =]
theorem glPSHAlgebra_unit (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    (glPSHAlgebra Fq K).unit = glUnit Fq K :=
  rfl

@[simp, grind =]
theorem glPSHAlgebra_mult (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {a b : ℕ}
    (ω₁ : (glPSHAlgebra Fq K).Ω a) (ω₂ : (glPSHAlgebra Fq K).Ω b)
    (ψ : (glPSHAlgebra Fq K).Ω (a + b)) :
    (glPSHAlgebra Fq K).mult ω₁ ω₂ ψ = glMult Fq K ω₁ ω₂ ψ :=
  rfl

end HopfAxiomAndPSHAlgebra

end RepresentationTheory.PSHAlgebra
