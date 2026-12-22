/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.Brandt
public import PaperLib.GroupTheory.Semigroup.RHeight

/-!
# $\mathcal{R}$-Ordering and $\mathcal{R}$-Height of Brandt Extensions

This module develops Green's $\mathcal{R}$-preorder, strict $\mathcal{R}$-order, and
$\mathcal{R}$-height on Brandt extensions $\mathcal{B}^0(S, I)$ over an arbitrary semigroup $S$
(without assuming $S$ is a group):

1. **Green's $\mathcal{R}$-relations on `Semigroup.BrandtSemigroup S I`**: complete
   characterizations of `Semigroup.GreenRLE` (`Semigroup.BrandtSemigroup.greenRLE_mk_iff`,
   `Semigroup.BrandtSemigroup.zero_greenRLE`, `Semigroup.BrandtSemigroup.greenRLE_zero_iff`) and
   the strict $\mathcal{R}$-order $(i, s, j) <_{\mathcal{R}} (k, t, \ell) \iff
   i = k \land s <_{\mathcal{R}} t$ (`Semigroup.BrandtSemigroup.greenRLT_mk_iff`), together with
   the group specialization (`Semigroup.BrandtSemigroup.greenRLE_mk_iff_of_group`).
2. **Global and principal-ideal $\mathcal{R}$-height**: `Semigroup.BrandtSemigroup.rHeight_eq`
   ($h_{\mathcal{R}}(\mathcal{B}^0(S, I)) = h_{\mathcal{R}}(S) + 1$ for any nonempty `I`) and
   `Semigroup.BrandtSemigroup.rHeight_principal_mk`
   ($h_{\mathcal{R}}((i_0, a, i_0) \mathcal{B}^0(S, I)^1) = h_{\mathcal{R}}(a S^1) + 2$ whenever
   $|I| \ge 2$).
3. **Concrete examples**: `Semigroup.BrandtSemigroup.rHeight_finMonogenic_two_one_fin2` and
   `Semigroup.BrandtSemigroup.not_greenRLE_mk_finMonogenic_two_one` (failure of row-only
   $\le_{\mathcal{R}}$-comparability over a non-group semigroup), and
   `Semigroup.BrandtSemigroup.rHeight_unit_fin2`,
   `Semigroup.BrandtSemigroup.rHeight_principal_mk_unit_fin2` (a principal right ideal whose
   $\mathcal{R}$-height strictly exceeds that of the ambient Brandt semigroup).

## Main results

- `Semigroup.BrandtSemigroup.zero_greenRLE`, `Semigroup.BrandtSemigroup.greenRLE_zero_iff`,
  `Semigroup.BrandtSemigroup.greenR_zero_iff_eq`,
  `Semigroup.BrandtSemigroup.zero_greenR_iff_eq`,
  `Semigroup.BrandtSemigroup.zero_greenRLT_mk`,
  `Semigroup.BrandtSemigroup.greenRLE_mk_iff`, `Semigroup.BrandtSemigroup.greenRLT_mk_iff`,
  `Semigroup.BrandtSemigroup.greenRLE_mk_iff_of_group`.
- `Semigroup.BrandtSemigroup.rHeight_eq`, `Semigroup.BrandtSemigroup.rHeight_principal_mk`.
- `Semigroup.BrandtSemigroup.rHeight_finMonogenic_two_one_fin2`,
  `Semigroup.BrandtSemigroup.not_greenRLE_mk_finMonogenic_two_one`,
  `Semigroup.BrandtSemigroup.rHeight_unit_fin2`,
  `Semigroup.BrandtSemigroup.rHeight_principal_mk_unit_fin2`.

## References

- J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New
  Series **12**, Oxford University Press, Oxford (1995), Chapters 2, 3, and 5, ISBN 0-19-851194-9.
- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups*, Vol. I, Mathematical
  Surveys **7**, American Mathematical Society, Providence, RI (1961), Chapters 2 and 3.
* Craig Miller, *The $\mathcal{R}$-height of semigroups and their bi-ideals*, arXiv:2204.03377
  (2022) (source licensed under CC BY 4.0).

## Tags

Brandt extension, Brandt semigroup, Green's relations, R-height, principal right ideal
-/

public section

namespace Semigroup

namespace BrandtSemigroup

private lemma greenRLE_iff_eq_or_exists_mul {S : Type*} [Semigroup S] {a b : S} :
    GreenRLE a b ↔ a = b ∨ ∃ s : S, b * s = a := by
  constructor
  · rintro ⟨u, hu⟩
    cases u with
    | one => exact Or.inl (WithOne.coe_inj.mp ((mul_one _).symm.trans hu)).symm
    | coe s => exact Or.inr ⟨s, WithOne.coe_inj.mp ((WithOne.coe_mul b s).trans hu)⟩
  · rintro (rfl | ⟨s, rfl⟩)
    · exact GreenRLE.refl _
    · exact greenRLE_mul_right b s

/-! ### 1. Green's $\mathcal{R}$-Relations on Arbitrary Brandt Extensions -/

section GreenROrder

variable {S I : Type*} [Semigroup S]

/-- The absorbing zero $0 \in \mathcal{B}^0(S, I)$ lies below every element in $\le_{\mathcal{R}}$.
-/
theorem zero_greenRLE (x : BrandtSemigroup S I) : GreenRLE 0 x :=
  greenRLE_iff.mpr ⟨(0 : BrandtSemigroup S I), by rw [← WithOne.coe_mul, mul_zero]⟩

/-- In `BrandtSemigroup S I`, $x \le_{\mathcal{R}} 0$ holds if and only if $x = 0$. -/
@[grind =] theorem greenRLE_zero_iff {x : BrandtSemigroup S I} :
    GreenRLE x 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact GreenRLE.refl 0⟩
  rcases greenRLE_iff_eq_or_exists_mul.mp h with rfl | ⟨y, hy⟩
  · rfl
  · exact ((zero_mul y).symm.trans hy).symm

/-- For an arbitrary semigroup $S$, $0$ forms a singleton $\mathcal{R}$-class in
`BrandtSemigroup S I`. -/
@[grind =] theorem greenR_zero_iff_eq {x : BrandtSemigroup S I} : GreenR x 0 ↔ x = 0 :=
  ⟨fun h ↦ greenRLE_zero_iff.mp h.1, by rintro rfl; exact GreenR.refl 0⟩

/-- Symmetric form: $0 \mathrel{\mathcal{R}} x \iff x = 0$ in `BrandtSemigroup S I`. -/
@[grind =] theorem zero_greenR_iff_eq {x : BrandtSemigroup S I} : GreenR 0 x ↔ x = 0 :=
  ⟨fun h ↦ greenR_zero_iff_eq.mp h.symm, by rintro rfl; exact GreenR.refl 0⟩

/-- Every nonzero triple $(i, s, j)$ lies strictly above $0$ in $\le_{\mathcal{R}}$. -/
theorem zero_greenRLT_mk (i : I) (s : S) (j : I) :
    GreenRLE (0 : BrandtSemigroup S I) (mk i s j) ∧ ¬ GreenRLE (mk i s j) 0 :=
  ⟨zero_greenRLE _, fun h ↦ mk_ne_zero i s j (greenRLE_zero_iff.mp h)⟩

/-- Characterization of $\le_{\mathcal{R}}$ on nonzero triples of `BrandtSemigroup S I` for an
arbitrary semigroup $S$. -/
theorem greenRLE_mk_iff {i j k l : I} {s t : S} :
    GreenRLE (mk i s j) (mk k t l) ↔ i = k ∧ ((s = t ∧ j = l) ∨ ∃ v : S, t * v = s) := by
  constructor
  · intro h
    rcases greenRLE_iff_eq_or_exists_mul.mp h with hEq | ⟨y, hmul⟩
    · rcases (mk.injEq i s j k t l).mp hEq with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · cases y with
      | zero =>
        change mk k t l * 0 = mk i s j at hmul
        rw [mul_zero] at hmul
        exact False.elim (zero_ne_mk i s j hmul)
      | mk m v n =>
        by_cases hlm : l = m
        · subst hlm
          rw [mk_mul_mk_same] at hmul
          rcases (mk.injEq k (t * v) n i s j).mp hmul with ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, Or.inr ⟨v, rfl⟩⟩
        · rw [mk_mul_mk_of_ne hlm] at hmul
          exact False.elim (zero_ne_mk i s j hmul)
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨v, rfl⟩⟩
    · exact GreenRLE.refl _
    · exact greenRLE_iff.mpr ⟨(mk l v j : BrandtSemigroup S I),
        by rw [← WithOne.coe_mul, mk_mul_mk_same]⟩

/-- Characterization of the strict $\mathcal{R}$-order on nonzero triples of `BrandtSemigroup S I`
for an arbitrary semigroup $S$: $(i, s, j) <_{\mathcal{R}} (k, t, \ell)$ iff $i = k$ and
$s <_{\mathcal{R}} t$. -/
@[grind =] theorem greenRLT_mk_iff {i j k l : I} {s t : S} :
    (GreenRLE (mk i s j) (mk k t l) ∧ ¬ GreenRLE (mk k t l) (mk i s j)) ↔
      i = k ∧ (GreenRLE s t ∧ ¬ GreenRLE t s) := by
  constructor
  · rintro ⟨hle, hnle⟩
    rcases greenRLE_mk_iff.mp hle with ⟨rfl, ⟨rfl, rfl⟩ | ⟨v, rfl⟩⟩
    · exact False.elim (hnle (GreenRLE.refl _))
    · refine ⟨rfl, greenRLE_mul_right t v, fun hts ↦ hnle ?_⟩
      rcases greenRLE_iff_eq_or_exists_mul.mp hts with hEq | ⟨w, hw⟩
      · exact greenRLE_mk_iff.mpr ⟨rfl, Or.inr ⟨v, (congrArg (· * v) hEq.symm).trans hEq.symm⟩⟩
      · exact greenRLE_mk_iff.mpr ⟨rfl, Or.inr ⟨w, hw⟩⟩
  · rintro ⟨rfl, hst, hnts⟩
    rcases greenRLE_iff_eq_or_exists_mul.mp hst with rfl | ⟨v, hv⟩
    · exact False.elim (hnts (GreenRLE.refl _))
    · refine ⟨greenRLE_mk_iff.mpr ⟨rfl, Or.inr ⟨v, hv⟩⟩, fun hback ↦ ?_⟩
      rcases greenRLE_mk_iff.mp hback with ⟨_, ⟨hts, _⟩ | ⟨w, hwm⟩⟩
      · exact hnts (hts ▸ GreenRLE.refl s)
      · exact hnts (hwm ▸ greenRLE_mul_right s w)

/-- Over a group $G$, $\le_{\mathcal{R}}$ on nonzero triples of `BrandtSemigroup G I` reduces to
row equality. -/
theorem greenRLE_mk_iff_of_group {G : Type*} [Group G] {i j k l : I} {g h : G} :
    GreenRLE (mk i g j) (mk k h l) ↔ i = k := by
  rw [greenRLE_mk_iff]
  exact ⟨fun ⟨hik, _⟩ ↦ hik, fun hik ↦ ⟨hik, Or.inr ⟨h⁻¹ * g, mul_inv_cancel_left h g⟩⟩⟩

end GreenROrder

/-! ### 2. Global and Principal-Ideal $\mathcal{R}$-Heights of Brandt Extensions -/

section RHeightFormulas

private lemma zero_mem_principal_mk {S I : Type*} [Semigroup S] (i₀ : I) (a : S) :
    (0 : BrandtSemigroup S I) ∈ RightIdeal.principal (mk i₀ a i₀) :=
  RightIdeal.mem_principal_iff.mpr (zero_greenRLE _)

private lemma mk_mem_principal_mk_of_mem {S I : Type*} [Semigroup S] (i₀ : I) {a w : S}
    (hw : w ∈ RightIdeal.principal a) :
    mk i₀ w i₀ ∈ RightIdeal.principal (mk i₀ a i₀ : BrandtSemigroup S I) := by
  rcases greenRLE_iff_eq_or_exists_mul.mp (RightIdeal.mem_principal_iff.mp hw) with
    hEq | ⟨s, rfl⟩
  · exact hEq ▸ RightIdeal.mem_principal_iff.mpr (GreenRLE.refl _)
  · exact RightIdeal.mem_principal_iff.mpr (greenRLE_mk_iff.mpr ⟨rfl, Or.inr ⟨s, rfl⟩⟩)

private lemma mk_mul_mem_principal_mk {S I : Type*} [Semigroup S] (i₀ j : I) (a s : S) :
    mk i₀ (a * s) j ∈ RightIdeal.principal (mk i₀ a i₀ : BrandtSemigroup S I) :=
  RightIdeal.mem_principal_iff.mpr (greenRLE_mk_iff.mpr ⟨rfl, Or.inr ⟨s, rfl⟩⟩)

private lemma exists_mem_principal_mk_of_ne_zero {S I : Type*} [Semigroup S] {i₀ : I} {a : S}
    {x : BrandtSemigroup S I}
    (hxB : x ∈ RightIdeal.principal (mk i₀ a i₀ : BrandtSemigroup S I)) (hx0 : x ≠ 0) :
    ∃ w ∈ RightIdeal.principal a, ∃ j : I, x = mk i₀ w j := by
  obtain ⟨i, y, j, rfl⟩ := exists_mk_of_ne_zero hx0
  rcases greenRLE_mk_iff.mp (RightIdeal.mem_principal_iff.mp hxB) with
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨s, rfl⟩⟩
  · exact ⟨y, RightIdeal.mem_principal_iff.mpr (GreenRLE.refl y), j, rfl⟩
  · exact ⟨a * s, RightIdeal.mem_principal_iff.mpr (greenRLE_mul_right a s), j, rfl⟩

private lemma zero_lt_mk_in_principal {S I : Type*} [Semigroup S] {i₀ : I} {a : S}
    (h0B : (0 : BrandtSemigroup S I) ∈ RightIdeal.principal (mk i₀ a i₀))
    {y : S} {j : I} (hmem : mk i₀ y j ∈ RightIdeal.principal (mk i₀ a i₀)) :
    let B := RightIdeal.principal (mk i₀ a i₀ : BrandtSemigroup S I)
    GreenRLE (⟨0, h0B⟩ : B) ⟨mk i₀ y j, hmem⟩ ∧
      ¬ GreenRLE (⟨mk i₀ y j, hmem⟩ : B) ⟨0, h0B⟩ := by
  refine ⟨greenRLE_iff.mpr ⟨(⟨0, h0B⟩ : RightIdeal.principal (mk i₀ a i₀)), ?_⟩, fun h ↦ ?_⟩
  · rw [← WithOne.coe_mul, WithOne.coe_inj]
    ext; change mk i₀ y j * 0 = 0; rw [mul_zero]
  · rcases greenRLE_iff_eq_or_exists_mul.mp h with hEq | ⟨z, hmul⟩
    · exact mk_ne_zero i₀ y j (congrArg Subtype.val hEq)
    · have hmul' : (0 : BrandtSemigroup S I) * z.val = mk i₀ y j := congrArg Subtype.val hmul
      rw [zero_mul] at hmul'
      exact zero_ne_mk i₀ y j hmul'

private lemma principal_mk_greenRLE_mk {S I : Type*} [Semigroup S] {i₀ : I} {a : S}
    {x y : RightIdeal.principal a} (hxy : GreenRLE x y) :
    GreenRLE
      (⟨mk i₀ x.val i₀, mk_mem_principal_mk_of_mem i₀ x.property⟩ :
        RightIdeal.principal (mk i₀ a i₀ : BrandtSemigroup S I))
      ⟨mk i₀ y.val i₀, mk_mem_principal_mk_of_mem i₀ y.property⟩ := by
  rcases greenRLE_iff_eq_or_exists_mul.mp hxy with hEq | ⟨w, hw⟩
  · exact (congrArg (fun z : RightIdeal.principal a ↦
      (⟨mk i₀ z.val i₀, mk_mem_principal_mk_of_mem i₀ z.property⟩ :
        RightIdeal.principal (mk i₀ a i₀ : BrandtSemigroup S I))) hEq) ▸
      GreenRLE.refl _
  · refine greenRLE_iff.mpr
      ⟨(⟨mk i₀ w.val i₀, mk_mem_principal_mk_of_mem i₀ w.property⟩ :
        RightIdeal.principal (mk i₀ a i₀ : BrandtSemigroup S I)), ?_⟩
    rw [← WithOne.coe_mul, WithOne.coe_inj]
    ext
    change mk i₀ y.val i₀ * mk i₀ w.val i₀ = mk i₀ x.val i₀
    rw [mk_mul_mk_same]
    exact congrArg (fun z ↦ mk i₀ z i₀) (congrArg Subtype.val hw)

private lemma principal_mk_greenRLT_mk {S I : Type*} [Semigroup S] {i₀ : I} {a : S}
    {x y : RightIdeal.principal a} (hlt : GreenRLE x y ∧ ¬ GreenRLE y x) :
    let B := RightIdeal.principal (mk i₀ a i₀ : BrandtSemigroup S I)
    GreenRLE (⟨mk i₀ x.val i₀, mk_mem_principal_mk_of_mem i₀ x.property⟩ : B)
        ⟨mk i₀ y.val i₀, mk_mem_principal_mk_of_mem i₀ y.property⟩ ∧
      ¬ GreenRLE (⟨mk i₀ y.val i₀, mk_mem_principal_mk_of_mem i₀ y.property⟩ : B)
        ⟨mk i₀ x.val i₀, mk_mem_principal_mk_of_mem i₀ x.property⟩ := by
  refine ⟨principal_mk_greenRLE_mk hlt.1, fun hback ↦ hlt.2 ?_⟩
  rcases greenRLE_iff_eq_or_exists_mul.mp hback with hEq | ⟨z, hmul⟩
  · have hxy : y = x := Subtype.ext ((mk.injEq _ _ _ _ _ _).mp (congrArg Subtype.val hEq)).2.1
    exact hxy ▸ GreenRLE.refl _
  · have hmul' : mk i₀ x.val i₀ * z.val = mk i₀ y.val i₀ := congrArg Subtype.val hmul
    have hz0 : z.val ≠ 0 := fun hz ↦ by
      rw [hz, mul_zero] at hmul'
      exact mk_ne_zero i₀ y.val i₀ hmul'.symm
    obtain ⟨w, hwA, r, hzr⟩ := exists_mem_principal_mk_of_ne_zero z.property hz0
    rw [hzr, mk_mul_mk_same] at hmul'
    have hw_eq : x.val * w = y.val := ((mk.injEq _ _ _ _ _ _).mp hmul').2.1
    exact greenRLE_iff.mpr ⟨(⟨w, hwA⟩ : RightIdeal.principal a),
      by rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Subtype.ext hw_eq⟩

private lemma rHeight_principal_mk_le {S I : Type*} [Semigroup S] (i₀ : I) (a : S) :
    rHeight (RightIdeal.principal (mk i₀ a i₀ : BrandtSemigroup S I)) ≤
      rHeight (RightIdeal.principal a) + 2 := by
  let A := RightIdeal.principal a
  let B := RightIdeal.principal (mk i₀ a i₀ : BrandtSemigroup S I)
  have hA_ne : Nonempty A := ⟨⟨a, RightIdeal.mem_principal_iff.mpr (GreenRLE.refl a)⟩⟩
  have h0B : (0 : BrandtSemigroup S I) ∈ B := zero_mem_principal_mk i₀ a
  by_cases htop : rHeight A = ⊤
  · change rHeight B ≤ rHeight A + 2
    rw [htop, top_add]
    exact le_top
  · obtain ⟨m, -, hm_eq⟩ := @exists_nat_rHeight_eq A _ hA_ne htop
    change rHeight B ≤ rHeight A + 2
    rw [hm_eq]
    have hnot : ¬ ((m + 3 : ℕ) : ℕ∞) ≤ rHeight B := by
      intro hle
      obtain ⟨d, hd⟩ := le_rHeight_iff.mp hle
      -- Step 1: Every element `d k.succ` (`k : Fin (m + 2)`) is nonzero.
      have hd_ne : ∀ k : Fin (m + 2), (d k.succ : BrandtSemigroup S I) ≠ 0 := fun k hk0 ↦ by
        have h0k := hd (Fin.succ_pos k)
        refine h0k.2 (greenRLE_iff.mpr ⟨(⟨0, h0B⟩ : B), ?_⟩)
        rw [← WithOne.coe_mul, WithOne.coe_inj]
        ext
        change (d 0).val * 0 = (d k.succ).val
        rw [mul_zero, hk0]
      choose c hcA j hj using
        fun k : Fin (m + 2) ↦ exists_mem_principal_mk_of_ne_zero (d k.succ).property (hd_ne k)
      let cA : Fin (m + 2) → A := fun k ↦ ⟨c k, hcA k⟩
      -- Step 2: Strict steps `k₁ < k₂` in `B` force `j k₂ = i₀` and `cA k₁ ≤_R_A cA k₂`.
      have hstep : ∀ ⦃k₁ k₂ : Fin (m + 2)⦄, k₁ < k₂ →
          j k₂ = i₀ ∧ GreenRLE (cA k₁) (cA k₂) := fun k₁ k₂ hk ↦ by
        have hlt := hd (Fin.succ_lt_succ_iff.mpr hk)
        rcases greenRLE_iff_eq_or_exists_mul.mp hlt.1 with hEq | ⟨z, hmul⟩
        · exact False.elim (hlt.2 (hEq ▸ GreenRLE.refl _))
        · have hmul' : (d k₂.succ).val * z.val = (d k₁.succ).val := congrArg Subtype.val hmul
          have hz0 : z.val ≠ 0 := fun hz ↦ by
            rw [hz, mul_zero] at hmul'
            exact hd_ne k₁ hmul'.symm
          obtain ⟨w, hwA, r, hzr⟩ := exists_mem_principal_mk_of_ne_zero z.property hz0
          rw [hj k₂, hzr, hj k₁] at hmul'
          by_cases hj2 : j k₂ = i₀
          · rw [hj2, mk_mul_mk_same] at hmul'
            rcases (mk.injEq i₀ ((c k₂) * w) r i₀ (c k₁) (j k₁)).mp hmul' with ⟨-, hcw, -⟩
            refine ⟨hj2, greenRLE_iff.mpr ⟨(⟨w, hwA⟩ : A), ?_⟩⟩
            rw [← WithOne.coe_mul, WithOne.coe_inj]
            exact Subtype.ext hcw
          · rw [mk_mul_mk_of_ne hj2] at hmul'
            exact False.elim (zero_ne_mk i₀ (c k₁) (j k₁) hmul')
      have hj_eq : ∀ k : Fin (m + 1), j k.succ = i₀ :=
        fun k ↦ (hstep (Fin.succ_pos k)).1
      -- Step 3: Since `rHeight A = m`, the `(m + 1)`-chain `cA k.succ` has a back-relation,
      -- which lifts back to `B` and contradicts strict monotonicity of `d`.
      let e : Fin (m + 1) → A := fun k ↦ cA k.succ
      have hm1_lt : ¬ ((m + 1 : ℕ) : ℕ∞) ≤ rHeight A := by
        rw [hm_eq]
        norm_cast
        omega
      have hex_ge : ∃ k₁ k₂ : Fin (m + 1), k₁ < k₂ ∧ GreenRLE (e k₂) (e k₁) := by
        by_contra hstrict
        push Not at hstrict
        exact hm1_lt (le_rHeight_iff.mpr ⟨e, fun k₁ k₂ hk ↦
          ⟨(hstep (Fin.succ_lt_succ_iff.mpr hk)).2, hstrict k₁ k₂ hk⟩⟩)
      obtain ⟨k₁, k₂, hk, hleA⟩ := hex_ge
      have hltB := hd (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hk))
      have hback : GreenRLE (d k₂.succ.succ) (d k₁.succ.succ) := by
        have hlift := principal_mk_greenRLE_mk (i₀ := i₀) hleA
        have hd₁ : d k₁.succ.succ =
            ⟨mk i₀ (e k₁).val i₀, mk_mem_principal_mk_of_mem i₀ (e k₁).property⟩ :=
          Subtype.ext ((hj k₁.succ).trans (congrArg (mk i₀ (e k₁).val) (hj_eq k₁)))
        have hd₂ : d k₂.succ.succ =
            ⟨mk i₀ (e k₂).val i₀, mk_mem_principal_mk_of_mem i₀ (e k₂).property⟩ :=
          Subtype.ext ((hj k₂.succ).trans (congrArg (mk i₀ (e k₂).val) (hj_eq k₂)))
        rwa [hd₁, hd₂]
      exact hltB.2 hback
    have hltB : rHeight B < ((m + 3 : ℕ) : ℕ∞) := lt_of_not_ge hnot
    have hle_m2 : rHeight B ≤ ((m + 2 : ℕ) : ℕ∞) := Order.le_of_lt_add_one hltB
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hle_m2

private lemma rHeight_principal_mk_step_up {S I : Type*} [Semigroup S] [Nontrivial I] (i₀ : I)
    (a : S) {m : ℕ} (hm1 : 1 ≤ m) (hmA : (m : ℕ∞) ≤ rHeight (RightIdeal.principal a)) :
    ((m + 2 : ℕ) : ℕ∞) ≤ rHeight (RightIdeal.principal (mk i₀ a i₀ : BrandtSemigroup S I)) := by
  let A := RightIdeal.principal a
  let B := RightIdeal.principal (mk i₀ a i₀ : BrandtSemigroup S I)
  have h0B : (0 : BrandtSemigroup S I) ∈ B := zero_mem_principal_mk i₀ a
  obtain ⟨c, hc⟩ := le_rHeight_iff.mp hmA
  have hm_pos : 0 < m := by omega
  let z₀ : Fin m := ⟨0, hm_pos⟩
  obtain ⟨j₁, hj₁⟩ := exists_ne i₀
  let b0 : BrandtSemigroup S I := mk i₀ ((c z₀).val * (a * a)) j₁
  have hb0_mem : b0 ∈ B := by
    have hprod : mk i₀ (c z₀).val i₀ * mk i₀ (a * a) j₁ ∈ B :=
      B.mul_mem' (mk_mem_principal_mk_of_mem i₀ (c z₀).property) (mk_mul_mem_principal_mk i₀ j₁ a a)
    rwa [mk_mul_mk_same] at hprod
  -- Step 1: Show `b0 <_{R_B} (i₀, c k, i₀)` for every `k : Fin m` since `j₁ ≠ i₀`.
  have hb0_lt_c : ∀ k : Fin m,
      GreenRLE (⟨b0, hb0_mem⟩ : B) ⟨mk i₀ (c k).val i₀, mk_mem_principal_mk_of_mem i₀
          (c k).property⟩ ∧
        ¬ GreenRLE (⟨mk i₀ (c k).val i₀, mk_mem_principal_mk_of_mem i₀ (c k).property⟩ : B)
          ⟨b0, hb0_mem⟩ := by
    intro k
    have hb0_z₀ : GreenRLE (⟨b0, hb0_mem⟩ : B)
        ⟨mk i₀ (c z₀).val i₀, mk_mem_principal_mk_of_mem i₀ (c z₀).property⟩ := by
      refine greenRLE_iff.mpr ⟨(⟨mk i₀ (a * a) j₁, mk_mul_mem_principal_mk i₀ j₁ a a⟩ : B), ?_⟩
      rw [← WithOne.coe_mul, WithOne.coe_inj]
      apply Subtype.ext
      change mk i₀ (c z₀).val i₀ * mk i₀ (a * a) j₁ = b0
      rw [mk_mul_mk_same]
    have h_z₀_k : GreenRLE
        (⟨mk i₀ (c z₀).val i₀, mk_mem_principal_mk_of_mem i₀ (c z₀).property⟩ : B)
        ⟨mk i₀ (c k).val i₀, mk_mem_principal_mk_of_mem i₀ (c k).property⟩ := by
      by_cases hk0 : k = z₀
      · subst hk0; exact GreenRLE.refl _
      · exact principal_mk_greenRLE_mk (hc (Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h))).1
    refine ⟨hb0_z₀.trans h_z₀_k, fun hback ↦ ?_⟩
    rcases greenRLE_iff_eq_or_exists_mul.mp hback with hEq | ⟨z, hmul⟩
    · exact hj₁ ((mk.injEq _ _ _ _ _ _).mp (congrArg Subtype.val hEq)).2.2.symm
    · have hmul' : b0 * z.val = mk i₀ (c k).val i₀ := congrArg Subtype.val hmul
      have hz0 : z.val ≠ 0 := fun hz ↦ by
        rw [hz, mul_zero] at hmul'
        exact mk_ne_zero i₀ (c k).val i₀ hmul'.symm
      obtain ⟨w, -, r, hzr⟩ := exists_mem_principal_mk_of_ne_zero z.property hz0
      rw [hzr] at hmul'
      change mk i₀ ((c z₀).val * (a * a)) j₁ * mk i₀ w r = mk i₀ (c k).val i₀ at hmul'
      rw [mk_mul_mk_of_ne hj₁] at hmul'
      exact mk_ne_zero i₀ (c k).val i₀ hmul'.symm
  -- Step 2: Assemble the strict chain `0 < b0 < (i₀, c 0, i₀) < ... < (i₀, c (m - 1), i₀)`.
  let fB : Fin (m + 2) → B :=
    Fin.cons ⟨0, h0B⟩ (Fin.cons ⟨b0, hb0_mem⟩
      fun k ↦ (⟨mk i₀ (c k).val i₀, mk_mem_principal_mk_of_mem i₀ (c k).property⟩ : B))
  refine le_rHeight_iff.mpr ⟨fB, fun i j hij ↦ ?_⟩
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd hij (lt_irrefl _)
    | succ j' =>
      induction j' using Fin.cases with
      | zero => exact zero_lt_mk_in_principal h0B hb0_mem
      | succ k => exact zero_lt_mk_in_principal h0B (mk_mem_principal_mk_of_mem i₀ (c k).property)
  | succ i' =>
    induction j using Fin.cases with
    | zero => exact absurd hij (Fin.succ_pos _).not_gt
    | succ j' =>
      have hij' := Fin.succ_lt_succ_iff.mp hij
      induction i' using Fin.cases with
      | zero =>
        induction j' using Fin.cases with
        | zero => exact absurd hij' (lt_irrefl _)
        | succ k => exact hb0_lt_c k
      | succ i'' =>
        induction j' using Fin.cases with
        | zero => exact absurd hij' (Fin.succ_pos _).not_gt
        | succ j'' => exact principal_mk_greenRLT_mk (hc (Fin.succ_lt_succ_iff.mp hij'))

/-- For any semigroup $S$ and any nonempty index set $I$,
$h_{\mathcal{R}}(\mathcal{B}^0(S, I)) = h_{\mathcal{R}}(S) + 1$. -/
theorem rHeight_eq (S I : Type*) [Semigroup S] [Nonempty I] :
    rHeight (BrandtSemigroup S I) = rHeight S + 1 := by
  refine ENat.eq_of_forall_natCast_le_iff fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    have hadd : ((m + 1 : ℕ) : ℕ∞) ≤ rHeight S + 1 ↔ (m : ℕ∞) ≤ rHeight S := by
      push_cast
      exact WithTop.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)
    rw [hadd]
    constructor
    · intro hm
      by_cases hm0 : m = 0
      · subst hm0; simp
      · obtain ⟨g, hg⟩ := le_rHeight_iff.mp hm
        have hg_ne : ∀ k : Fin m, g k.succ ≠ 0 := fun k h0 ↦ by
          have h0k := hg (Fin.succ_pos k)
          rw [h0] at h0k
          exact h0k.2 (zero_greenRLE _)
        choose row val col hmk using fun k : Fin m ↦ exists_mk_of_ne_zero (hg_ne k)
        refine le_rHeight_iff.mpr ⟨val, fun i j hij ↦ ?_⟩
        have hlt := hg (Fin.succ_lt_succ_iff.mpr hij)
        rw [hmk i, hmk j, greenRLT_mk_iff] at hlt
        exact hlt.2
    · intro hm
      obtain ⟨f, hf⟩ := le_rHeight_iff.mp hm
      let i₀ : I := Classical.arbitrary I
      let g : Fin (m + 1) → BrandtSemigroup S I := Fin.cons 0 fun k ↦ mk i₀ (f k) i₀
      refine le_rHeight_iff.mpr ⟨g, fun i j hij ↦ ?_⟩
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j' => exact zero_greenRLT_mk i₀ (f j') i₀
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.succ_pos _).not_gt
        | succ j' => exact greenRLT_mk_iff.mpr ⟨rfl, hf (Fin.succ_lt_succ_iff.mp hij)⟩

/-- **Principal right-ideal $\mathcal{R}$-height of Brandt extensions**: for any semigroup $S$,
element $a \in S$, index set $I$ with $|I| \ge 2$, and $i_0 \in I$, setting $A = a S^1$ and
$B = (i_0, a, i_0) \mathcal{B}^0(S, I)^1$, we have
$h_{\mathcal{R}}(B) = h_{\mathcal{R}}(A) + 2$. -/
theorem rHeight_principal_mk {S I : Type*} [Semigroup S] [Nontrivial I] (i₀ : I) (a : S) :
    rHeight (RightIdeal.principal (mk i₀ a i₀ : BrandtSemigroup S I)) =
      rHeight (RightIdeal.principal a) + 2 := by
  let A := RightIdeal.principal a
  let B := RightIdeal.principal (mk i₀ a i₀ : BrandtSemigroup S I)
  have hA_ne : Nonempty A := ⟨⟨a, RightIdeal.mem_principal_iff.mpr (GreenRLE.refl a)⟩⟩
  refine le_antisymm (rHeight_principal_mk_le i₀ a) ?_
  refine ENat.forall_natCast_le_iff_le.mp fun n hn ↦ ?_
  change (n : ℕ∞) ≤ rHeight A + 2 at hn
  by_cases hn2 : n ≤ 2
  · have h1A : (1 : ℕ∞) ≤ rHeight A := @one_le_rHeight A _ hA_ne
    have hn3 : (n : ℕ∞) ≤ ((1 + 2 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : n ≤ 1 + 2)
    exact le_trans hn3 (rHeight_principal_mk_step_up i₀ a le_rfl h1A)
  · have hm1 : 1 ≤ n - 2 := by omega
    have hmn : n = (n - 2) + 2 := by omega
    have hmA : ((n - 2 : ℕ) : ℕ∞) ≤ rHeight A := by
      rw [hmn, Nat.cast_add, Nat.cast_ofNat] at hn
      exact (WithTop.add_le_add_iff_right (by decide : (2 : ℕ∞) ≠ ⊤)).mp hn
    rw [hmn, Nat.cast_add, Nat.cast_ofNat]
    exact rHeight_principal_mk_step_up i₀ a hm1 hmA

end RHeightFormulas

/-! ### 3. Concrete Examples -/

section ConcreteExamples

/-- The Brandt extension `BrandtSemigroup (FinMonogenic 2 1) (Fin 2)` has $\mathcal{R}$-height
$3$. -/
theorem rHeight_finMonogenic_two_one_fin2 :
    rHeight (BrandtSemigroup (FinMonogenic 2 1) (Fin 2)) = 3 := by
  rw [rHeight_eq, witness_finMonogenic_two_one_rHeight.2]
  norm_num

/-- Unlike the group case (`greenRLE_mk_iff_of_group`), in a Brandt extension over a non-group
semigroup, two nonzero triples with the same row and semigroup entry need not be
$\le_{\mathcal{R}}$-comparable. -/
theorem not_greenRLE_mk_finMonogenic_two_one :
    ¬ GreenRLE (mk (0 : Fin 2) (FinMonogenic.gen : FinMonogenic 2 1) 0)
        (mk 0 FinMonogenic.gen 1) := by
  intro h
  rcases greenRLE_mk_iff.mp h with ⟨-, ⟨-, hcol⟩ | ⟨v, hv⟩⟩
  · exact absurd hcol (by decide)
  · have hval := congrArg (fun a : FinMonogenic 2 1 ↦ a.val.val) hv
    rw [FinMonogenic.val_mul, FinMonogenic.val_gen, finMonogenicClamp_def] at hval
    simp at hval

/-- Combined summary for `BrandtSemigroup (FinMonogenic 2 1) (Fin 2)`: nontriviality,
$\mathcal{R}$-height $3$, and failure of row-only $\le_{\mathcal{R}}$-comparability. -/
theorem witness_brandt_finMonogenic_two_one :
    Nontrivial (BrandtSemigroup (FinMonogenic 2 1) (Fin 2)) ∧
      rHeight (BrandtSemigroup (FinMonogenic 2 1) (Fin 2)) = 3 ∧
      ¬ GreenRLE (mk (0 : Fin 2) (FinMonogenic.gen : FinMonogenic 2 1) 0)
          (mk 0 FinMonogenic.gen 1) := by
  have : Nonempty (FinMonogenic 2 1) := ⟨FinMonogenic.gen⟩
  exact ⟨nontrivial_of_nonempty, rHeight_finMonogenic_two_one_fin2,
    not_greenRLE_mk_finMonogenic_two_one⟩

/-- The $5$-element Brandt semigroup `BrandtSemigroup Unit (Fin 2)` has $\mathcal{R}$-height $2$.
-/
theorem rHeight_unit_fin2 :
    rHeight (BrandtSemigroup Unit (Fin 2)) = 2 := by
  have h1 : rHeight Unit = 1 :=
    (isRightSimple_iff_forall_exists_mul.mpr fun _ _ ↦ ⟨(), rfl⟩).rHeight_eq_one
  rw [rHeight_eq, h1]
  norm_num

/-- In the $5$-element Brandt semigroup `BrandtSemigroup Unit (Fin 2)`, the principal right ideal
generated by `(0, (), 0)` has $\mathcal{R}$-height $3$, strictly exceeding the ambient
$\mathcal{R}$-height $2$. -/
theorem rHeight_principal_mk_unit_fin2 :
    rHeight (RightIdeal.principal (mk (0 : Fin 2) () 0 : BrandtSemigroup Unit (Fin 2))) = 3 := by
  have hA1 : rHeight (RightIdeal.principal (() : Unit)) = 1 := by
    have : Nonempty (RightIdeal.principal (() : Unit)) :=
      ⟨⟨(), RightIdeal.mem_principal_iff.mpr (GreenRLE.refl _)⟩⟩
    have : Subsingleton (RightIdeal.principal (() : Unit)) :=
      ⟨fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext rfl⟩
    exact (isRightSimple_iff_forall_exists_mul.mpr fun _ b ↦
      ⟨b, Subsingleton.elim _ _⟩).rHeight_eq_one
  rw [rHeight_principal_mk, hA1]
  norm_num

/-- Combined summary for `BrandtSemigroup Unit (Fin 2)`: nontriviality, ambient
$\mathcal{R}$-height $2$, and principal right-ideal $\mathcal{R}$-height $3$. -/
theorem witness_brandt_unit_fin2 :
    Nontrivial (BrandtSemigroup Unit (Fin 2)) ∧
      rHeight (BrandtSemigroup Unit (Fin 2)) = 2 ∧
      rHeight (RightIdeal.principal (mk (0 : Fin 2) () 0 : BrandtSemigroup Unit (Fin 2))) = 3 :=
  ⟨inferInstance, rHeight_unit_fin2, rHeight_principal_mk_unit_fin2⟩

end ConcreteExamples

end BrandtSemigroup

end Semigroup
