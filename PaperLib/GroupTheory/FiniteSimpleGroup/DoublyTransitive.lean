module

public import PaperLib.GroupTheory.FiniteSimpleGroup.DoublyTransitive.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Defs
public import PaperLib.Meta.Megatheorem

import PaperLib.GroupTheory.FiniteSimpleGroup.DoublyTransitive.ActionToSocle

/-!
# Classification of Finite Doubly Transitive Groups and Hering's Theorem

This module builds on `PaperLib.GroupTheory.FiniteSimpleGroup.DoublyTransitive.Basic`
(the affine and almost simple models of finite $2$-transitive permutation groups and Hering's
transitive linear classification list), establishes the unified Cameron–Hering–Liebeck–Praeger
action-level classification of finite $2$-transitive permutation groups as a single canonical
megatheorem, proves the unconditional (standard Lean axioms) structural bridges for affine
semidirect socles and conjugation invariance of Hering's list, deduces both the action-level and
socle–degree Cameron–Praeger classifications and Hering's transitive linear classification as
`@[megatheorem_corollary]` consequences, and proves unmarked (under standard Lean axioms)
base-case and hypothesis-sharpness witnesses:

1. **Structural bridges (under standard Lean axioms)**:
   `PaperLib.MulAction.socle_affineSemidirectSubgroup_eq_translations` (uniqueness of the
   translation minimal normal subgroup in $\mathbb{F}_p^d \rtimes G_0$),
   `PaperLib.MulAction.HasHeringAffineDecomposition.isAffineTwoTransitive`, and
   `PaperLib.LinearEquiv.IsHeringTransitiveLinear.of_conj`.
2. **Unified classification megatheorem and corollaries**:
   `PaperLib.MulAction.classification_doublyTransitive` classifies every finite faithful
   $2$-transitive permutation action of degree at least $2$ as either admitting a Hering affine
   decomposition (`PaperLib.MulAction.HasHeringAffineDecomposition`) or belonging to one of the ten
   explicit almost simple Table 7.4 actions (`MulAction.IsAlmostSimpleTwoTransitiveAction`). From
   it we deduce `PaperLib.MulAction.cameronPraeger_doublyTransitiveAction`,
   `PaperLib.MulAction.cameronPraeger_doublyTransitive`,
   `PaperLib.MulAction.xor_isAffine_isAlmostSimple_of_two_pretransitive`,
   `PaperLib.LinearEquiv.hering_transitiveLinear`, and
   `PaperLib.MulAction.hering_affineTwoTransitive`.
3. **Witnesses (under standard Lean axioms)**: $\mathrm{Sym}(\mathbb{Z}/3\mathbb{Z})$ (affine
   $2$-transitive and Hering affine decomposition), $A_5$ on `Fin 5` (almost simple), $C_4$ on
   $\mathbb{Z}/4\mathbb{Z}$ ($1$-transitive sharpness), $\mathrm{GL}_1(\mathbb{F}_3)$ and
   $\mathrm{GL}_2(\mathbb{F}_2)$ (Hering base cases), and
   $\langle \mathrm{swap}_{0,1} \rangle \le \mathrm{GL}_3(\mathbb{F}_2)$ (Hering sharpness).

## Main results

- `PaperLib.MulAction.socle_affineSemidirectSubgroup_eq_translations`,
  `PaperLib.MulAction.HasHeringAffineDecomposition.isAffineTwoTransitive`,
  `PaperLib.LinearEquiv.IsHeringTransitiveLinear.of_conj`.
- `PaperLib.MulAction.classification_doublyTransitive` (`megatheorem`),
  `PaperLib.MulAction.cameronPraeger_doublyTransitiveAction` (`@[megatheorem_corollary]`),
  `PaperLib.MulAction.cameronPraeger_doublyTransitive` (`@[megatheorem_corollary]`),
  `PaperLib.MulAction.xor_isAffine_isAlmostSimple_of_two_pretransitive`
  (`@[megatheorem_corollary]`),
  `PaperLib.LinearEquiv.hering_transitiveLinear` (`@[megatheorem_corollary]`),
  `PaperLib.MulAction.hering_affineTwoTransitive` (`@[megatheorem_corollary]`).
- `PaperLib.Subgroup.socle_perm_zmod_three`,
  `PaperLib.MulAction.isAffineTwoTransitive_perm_zmod_three`,
  `PaperLib.MulAction.cameronPraeger_baseCase_perm_zmod_three`,
  `PaperLib.MulAction.isAlmostSimpleTwoTransitivePair_alternatingGroup_fin_five`,
  `PaperLib.MulAction.not_isAlmostSimpleTwoTransitivePair_zmod_two_two`,
  `PaperLib.MulAction.isAlmostSimpleTwoTransitive_alternatingGroup_fin_five`,
  `PaperLib.MulAction.cameronPraeger_baseCase_alternatingGroup_fin_five`,
  `PaperLib.MulAction.cameronPraeger_sharpness_zpowers_addLeft_zmod_four`,
  `PaperLib.LinearEquiv.isHeringInfiniteFamily_dim_one`,
  `PaperLib.LinearEquiv.hering_baseCase_top_three_one`,
  `PaperLib.LinearEquiv.hering_baseCase_top_two_two`,
  `PaperLib.LinearEquiv.hering_sharpness_zpowers_swap_two_three`,
  `PaperLib.MulAction.hasHeringAffineDecomposition_perm_zmod_three`.

## References

- P. J. Cameron, *Finite permutation groups and finite simple groups*, Bull. London Math. Soc.
  **13** (1981), no. 1, 1–22, §5 (Theorem 5.3), DOI: `10.1112/blms/13.1.1`.
- P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts, vol. 45,
  Cambridge University Press, Cambridge (1999), §7.3–7.4 and Tables 7.3–7.4 (pp. 193–198),
  ISBN: `978-0-521-65378-7`, DOI: `10.1017/CBO9780511623677`.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics, vol. 163,
  Springer-Verlag, New York (1996), §7.7 (pp. 235–245, Tables 7.3–7.4),
  ISBN: `978-0-387-94599-6`, DOI: `10.1007/978-1-4612-0731-3`.
- C. Hering, *Transitive linear groups and linear groups which contain irreducible subgroups of
  prime order*, Geom. Dedicata **2** (1974), 425–460, DOI: `10.1007/BF00147570`; II, J. Algebra
  **93** (1985), no. 1, 151–164, DOI: `10.1016/0021-8693(85)90179-6`.
- M. W. Liebeck, *The affine permutation groups of rank three*, Proc. London Math. Soc. (3) **54**
  (1987), no. 3, 477–516, Appendix 1, DOI: `10.1112/plms/s3-54.3.477`.
-/

public section

/-! ### Section 3.5: Unconditional structural bridges (standard Lean axioms) -/

namespace PaperLib

section AffineSocleAndConjugation

private lemma affineSemidirectSubgroup_constVAdd_mem {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (G₀ : Subgroup (V ≃ₗ[R] V)) (v : V) :
    AffineEquiv.constVAdd R V v ∈ PaperLib.MulAction.affineSemidirectSubgroup R V G₀ := by
  rw [PaperLib.MulAction.mem_affineSemidirectSubgroup_iff_linear_mem]
  have hlin : (AffineEquiv.constVAdd R V v).linear = 1 := by
    apply _root_.LinearEquiv.ext
    intro x
    change (AffineEquiv.constVAdd R V v).linear x = x
    have h := (AffineEquiv.constVAdd R V v).map_vadd 0 x
    simp only [vadd_eq_add, add_zero, AffineEquiv.constVAdd_apply] at h
    exact add_left_cancel (by rw [add_comm]; exact h.symm)
  rw [hlin]
  exact G₀.one_mem

private lemma affineSemidirectSubgroup_apply_eq_add_linear {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (f : V ≃ᵃ[R] V) (x : V) :
    f x = f 0 + f.linear x := by
  simpa only [vadd_eq_add, add_zero, add_comm] using f.map_vadd 0 x

private lemma conj_constVAdd_eq {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (h : V ≃ᵃ[R] V) (v : V) :
    h * AffineEquiv.constVAdd R V v * h⁻¹ = AffineEquiv.constVAdd R V (h.linear v) := by
  apply AffineEquiv.ext
  intro x
  change h (v + h.symm x) = h.linear v + x
  have h1 := h.map_vadd (h.symm x) v
  simp only [vadd_eq_add, AffineEquiv.apply_symm_apply] at h1
  exact h1

/-- In any affine semidirect subgroup
$H = \mathbb{F}_p^d \rtimes G_0 \le \mathrm{AGL}_d(\mathbb{F}_p)$ with $p$ prime, $d \ge 1$, and
$G_0 \le \mathrm{GL}_d(\mathbb{F}_p)$ acting transitively on $\mathbb{F}_p^d \setminus \{0\}$, the
translation subgroup is the unique minimal normal subgroup of $H$, and therefore equals
$\mathrm{Soc}(H)$. -/
theorem MulAction.socle_affineSemidirectSubgroup_eq_translations {p d : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (G₀ : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)))
    (htrans : ∀ u w : Fin d → ZMod p, u ≠ 0 → w ≠ 0 →
      ∃ g₀ : G₀, (g₀ : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) u = w) :
    let V := Fin d → ZMod p
    let H := PaperLib.MulAction.affineSemidirectSubgroup (ZMod p) V G₀
    Subgroup.socle H = (AffineEquiv.constVAddHom (ZMod p) V).range.subgroupOf H := by
  intro V H
  let T : Subgroup H := (AffineEquiv.constVAddHom (ZMod p) V).range.subgroupOf H
  have : Fact p.Prime := ⟨hp⟩
  have hT_normal : T.Normal := by
    refine ⟨fun t ht h ↦ ?_⟩
    obtain ⟨v, hv⟩ := ht
    change (h.val * t.val * h.val⁻¹) ∈ (AffineEquiv.constVAddHom (ZMod p) V).range
    have ht_eq : t.val = AffineEquiv.constVAdd (ZMod p) V v.toAdd := hv.symm
    refine ⟨Multiplicative.ofAdd (h.val.linear v.toAdd), ?_⟩
    change AffineEquiv.constVAdd (ZMod p) V (h.val.linear v.toAdd) = h.val * t.val * h.val⁻¹
    rw [ht_eq, conj_constVAdd_eq]
  have hT_ne_bot : T ≠ ⊥ := by
    intro hbot
    let e₀ : V := Pi.single ⟨0, by omega⟩ (1 : ZMod p)
    let τ : H := ⟨AffineEquiv.constVAdd (ZMod p) V e₀, affineSemidirectSubgroup_constVAdd_mem G₀ e₀⟩
    have hτT : τ ∈ T := ⟨Multiplicative.ofAdd e₀, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hτT
    have h0 : τ.val 0 = (1 : H).val 0 := congrArg (fun x : H ↦ x.val 0) hτT
    have he₀ : e₀ = 0 := by
      simpa only [τ, AffineEquiv.constVAdd_apply, vadd_eq_add, add_zero, Subgroup.coe_one,
        AffineEquiv.coe_one, id_eq] using h0
    have h10 : (1 : ZMod p) = 0 := by
      have h0' : e₀ ⟨0, by omega⟩ = (0 : ZMod p) := congrFun he₀ ⟨0, by omega⟩
      simpa only [e₀, Pi.single_eq_same] using h0'
    exact one_ne_zero h10
  have hT_min : _root_.Subgroup.IsMinimalNormal T := by
    refine _root_.Subgroup.isMinimalNormal_iff.mpr ⟨hT_normal, hT_ne_bot, fun N hNT hN ↦ ?_⟩
    by_cases hNbot : N = ⊥
    · exact Or.inl hNbot
    · right
      refine le_antisymm hNT fun t ht ↦ ?_
      obtain ⟨v, hv⟩ := ht
      by_cases hv0 : v.toAdd = 0
      · have ht1 : t = 1 := Subtype.ext <| AffineEquiv.ext fun x ↦ by
          have ht_eq : t.val = AffineEquiv.constVAdd (ZMod p) V v.toAdd := hv.symm
          rw [ht_eq, hv0]; exact zero_add x
        rw [ht1]; exact N.one_mem
      · have hN_ne : ∃ n ∈ N, n ≠ 1 := by
          by_contra hall; push Not at hall
          exact hNbot (eq_bot_iff.mpr fun n hn ↦ Subgroup.mem_bot.mpr (hall n hn))
        obtain ⟨n, hnN, hn1⟩ := hN_ne
        obtain ⟨u, hu⟩ := hNT hnN
        have hu0 : u.toAdd ≠ 0 := fun hu0 ↦ hn1 <| Subtype.ext <| AffineEquiv.ext fun x ↦ by
          have hn_eq : n.val = AffineEquiv.constVAdd (ZMod p) V u.toAdd := hu.symm
          rw [hn_eq, hu0]; exact zero_add x
        obtain ⟨g₀, hg₀⟩ := htrans u.toAdd v.toAdd hu0 hv0
        let hlin : H := PaperLib.MulAction.affineSemidirectMulEquiv (ZMod p) V G₀ ⟨1, g₀⟩
        have hconj : hlin * n * hlin⁻¹ ∈ N := hN.conj_mem n hnN hlin
        have hconj_eq : hlin * n * hlin⁻¹ = t := by
          apply Subtype.ext
          change hlin.val * n.val * hlin.val⁻¹ = t.val
          have hn_eq : n.val = AffineEquiv.constVAdd (ZMod p) V u.toAdd := hu.symm
          have ht_eq : t.val = AffineEquiv.constVAdd (ZMod p) V v.toAdd := hv.symm
          rw [hn_eq, conj_constVAdd_eq, ht_eq]
          have hlin_eq : hlin.val.linear = (g₀ : V ≃ₗ[ZMod p] V) :=
            PaperLib.MulAction.affineSemidirectToAGL_linear G₀ ⟨1, g₀⟩
          rw [hlin_eq, hg₀]
        rwa [← hconj_eq]
  refine le_antisymm (Subgroup.socle_le_iff.mpr fun N hN ↦ ?_)
    (_root_.Subgroup.le_socle hT_min)
  by_cases hNT : N = T
  · exact hNT.le
  · exfalso
    have hcent : N ≤ Subgroup.centralizer (T : Set H) :=
      hT_min.le_centralizer_of_ne hN (Ne.symm hNT)
    have hNleT : N ≤ T := fun n hn ↦ by
      have hn_lin : n.val.linear = 1 := by
        apply _root_.LinearEquiv.ext
        intro w
        let τw : H := ⟨AffineEquiv.constVAdd (ZMod p) V w,
          affineSemidirectSubgroup_constVAdd_mem G₀ w⟩
        have hτwT : τw ∈ T := ⟨Multiplicative.ofAdd w, rfl⟩
        have hcomm : τw * n = n * τw := hcent hn τw hτwT
        have h0 := congrArg (fun x : H ↦ x.val 0) hcomm
        change w + n.val 0 = n.val (w + 0) at h0
        rw [add_zero, affineSemidirectSubgroup_apply_eq_add_linear n.val w, add_comm w] at h0
        exact add_left_cancel h0.symm
      refine ⟨Multiplicative.ofAdd (n.val 0), AffineEquiv.ext fun x ↦ ?_⟩
      change n.val 0 + x = n.val x
      rw [affineSemidirectSubgroup_apply_eq_add_linear n.val x, hn_lin]
      rfl
    have hinf : N ⊓ T = ⊥ := disjoint_iff.mp (hN.disjoint_of_ne hT_min hNT)
    have hNbot : N = ⊥ := by rwa [inf_eq_left.mpr hNleT] at hinf
    exact hN.ne_bot hNbot

/-- Every group action $(G, \Omega)$ admitting a Hering affine decomposition is an affine
$2$-transitive action (proved strictly under standard Lean axioms). -/
theorem MulAction.HasHeringAffineDecomposition.isAffineTwoTransitive {G Ω : Type*} [Group G]
    [_root_.MulAction G Ω] (h : PaperLib.MulAction.HasHeringAffineDecomposition G Ω) :
    PaperLib.MulAction.IsAffineTwoTransitive G Ω := by
  obtain ⟨p, d, hp, G₀, hd, hcard, htrans, _, φ, e, heq⟩ := h
  let V := Fin d → ZMod p
  let H := PaperLib.MulAction.affineSemidirectSubgroup (ZMod p) V G₀
  let T : Subgroup H := (AffineEquiv.constVAddHom (ZMod p) V).range.subgroupOf H
  have hsocH : Subgroup.socle H = T :=
    MulAction.socle_affineSemidirectSubgroup_eq_translations hp hd G₀ htrans
  have hmapSoc : (Subgroup.socle G).map φ.toMonoidHom = T := by
    change (Subgroup.socle G).map (φ : G →* H) = T
    rw [φ.map_socle, hsocH]
  let eTV : T ≃* Multiplicative V :=
    { toFun := fun t ↦ Multiplicative.ofAdd (t.val.val 0)
      invFun := fun v ↦ ⟨⟨AffineEquiv.constVAdd (ZMod p) V v.toAdd,
        affineSemidirectSubgroup_constVAdd_mem G₀ v.toAdd⟩, ⟨v, rfl⟩⟩
      left_inv := fun ⟨⟨f, hf⟩, ⟨v, hv⟩⟩ ↦ Subtype.ext <| Subtype.ext <| AffineEquiv.ext fun x ↦ by
        have hf_eq : f = AffineEquiv.constVAdd (ZMod p) V v.toAdd := hv.symm
        change f 0 + x = f x
        rw [hf_eq]; simp only [AffineEquiv.constVAdd_apply, vadd_eq_add, add_zero]
      right_inv := fun v ↦ Multiplicative.toAdd.injective (add_zero v.toAdd)
      map_mul' := fun ⟨⟨f₁, _⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨f₂, _⟩, ⟨v₂, hv₂⟩⟩ ↦
        Multiplicative.toAdd.injective <| by
          have h1 : f₁ = AffineEquiv.constVAdd (ZMod p) V v₁.toAdd := hv₁.symm
          have h2 : f₂ = AffineEquiv.constVAdd (ZMod p) V v₂.toAdd := hv₂.symm
          change f₁ (f₂ 0) = f₁ 0 + f₂ 0
          rw [h1, h2]; simp only [AffineEquiv.constVAdd_apply, vadd_eq_add, add_zero] }
  let eSocT : Subgroup.socle G ≃* T :=
    (Subgroup.equivMapOfInjective (Subgroup.socle G) φ.toMonoidHom φ.injective).trans
      (MulEquiv.subgroupCongr hmapSoc)
  refine ⟨p, d, G₀, hp, hd, hcard, ?_, ?_, ⟨eSocT.trans eTV⟩, htrans, φ, e, heq, hmapSoc⟩
  · refine ⟨fun x y ↦ ?_⟩
    let v : V := e y - e x
    let t : T := ⟨⟨AffineEquiv.constVAdd (ZMod p) V v,
      affineSemidirectSubgroup_constVAdd_mem G₀ v⟩, ⟨Multiplicative.ofAdd v, rfl⟩⟩
    refine ⟨eSocT.symm t, e.injective ?_⟩
    change e ((eSocT.symm t : G) • x) = e y
    rw [heq]
    have hφt : φ (eSocT.symm t : G) = t.val := by
      have happly := eSocT.apply_symm_apply t
      exact congrArg Subtype.val happly
    rw [hφt]
    change (e y - e x) + e x = e y
    exact sub_add_cancel (e y) (e x)
  · intro ω
    rw [eq_bot_iff]
    rintro ⟨g, hg⟩ hfix
    have hφg : φ g ∈ T := hmapSoc ▸ ⟨g, hg, rfl⟩
    obtain ⟨v, hv⟩ := hφg
    have heω : e (g • ω) = e ω := congrArg e hfix
    rw [heq] at heω
    have hfg : (φ g : V ≃ᵃ[ZMod p] V) = AffineEquiv.constVAdd (ZMod p) V v.toAdd := hv.symm
    rw [hfg] at heω
    change v.toAdd + e ω = e ω at heω
    have hv0 : v.toAdd = 0 := add_right_cancel (by simpa only [zero_add] using heω)
    have hφ1 : φ g = 1 := Subtype.ext <| AffineEquiv.ext fun x ↦ by
      rw [hfg, hv0]; exact zero_add x
    exact Subgroup.mem_bot.mpr (Subtype.ext (φ.injective (hφ1.trans (map_one φ).symm)))

private lemma map_derivedSeries_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (n : ℕ) :
    (Subgroup.derivedSeries G₁ n).map e.toMonoidHom = Subgroup.derivedSeries G₂ n := by
  induction n with
  | zero =>
    rw [Subgroup.derivedSeries_zero, Subgroup.derivedSeries_zero]
    exact Subgroup.map_top_of_surjective e.toMonoidHom e.surjective
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator, ih]

private noncomputable def derivedCoreMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    ↥(⨅ n : ℕ, Subgroup.derivedSeries G₁ n) ≃* ↥(⨅ n : ℕ, Subgroup.derivedSeries G₂ n) :=
  let hEq : (⨅ n : ℕ, Subgroup.derivedSeries G₁ n).map e.toMonoidHom =
      ⨅ n : ℕ, Subgroup.derivedSeries G₂ n := by
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_iInf]
    refine ⟨fun ⟨x, hx, hxy⟩ n ↦ ?_, fun hy ↦ ⟨e.symm y, fun n ↦ ?_, e.apply_symm_apply y⟩⟩
    · rw [← map_derivedSeries_eq e n]; exact ⟨x, hx n, hxy⟩
    · have hyn : y ∈ (Subgroup.derivedSeries G₁ n).map e.toMonoidHom := by
        rw [map_derivedSeries_eq e n]; exact hy n
      obtain ⟨x, hx, hxy⟩ := hyn
      have : e.symm y = x := e.injective (by rw [e.apply_symm_apply]; exact hxy.symm)
      rwa [this]
  (Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).trans (MulEquiv.subgroupCongr hEq)

private def centerQuotientMulEquiv {H₁ H₂ : Type*} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    (H₁ ⧸ Subgroup.center H₁) ≃* (H₂ ⧸ Subgroup.center H₂) :=
  QuotientGroup.congr (Subgroup.center H₁) (Subgroup.center H₂) e <| by
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
    refine ⟨fun ⟨x, hx, hxy⟩ z ↦ ?_, fun hy ↦ ⟨e.symm y, fun z ↦ ?_, e.apply_symm_apply y⟩⟩
    · change e x = y at hxy
      rw [← hxy]
      simpa only [map_mul, e.apply_symm_apply] using congrArg e (hx (e.symm z))
    · exact e.injective (by simpa only [map_mul, e.apply_symm_apply] using hy (e z))

private lemma map_normal_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    {N : Subgroup G₁} (hN : N.Normal) : (N.map e.toMonoidHom).Normal := by
  refine ⟨fun y hy g ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := hy
  refine ⟨e.symm g * x * (e.symm g)⁻¹, hN.conj_mem x hx (e.symm g), ?_⟩
  change e (e.symm g * x * (e.symm g)⁻¹) = g * y * g⁻¹
  have hxy' : e x = y := hxy
  rw [map_mul, map_mul, map_inv, e.apply_symm_apply, hxy']

private lemma isSolvable_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (h₂ : Group.IsSolvable G₂) : Group.IsSolvable G₁ := by
  have : Group.IsSolvable G₂ := h₂
  exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

/-- Conjugation invariance of `PaperLib.LinearEquiv.IsHeringTransitiveLinear` inside
$\mathrm{GL}_d(\mathbb{F}_p)$ (proved strictly under standard Lean axioms). -/
theorem LinearEquiv.IsHeringTransitiveLinear.of_conj {p d : ℕ} [Fact p.Prime]
    {G₀ G₀' : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))}
    (L : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))
    (hconj : ∀ g : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p),
      g ∈ G₀ ↔ (L.symm.trans g).trans L ∈ G₀')
    (h' : PaperLib.LinearEquiv.IsHeringTransitiveLinear p d G₀') :
    PaperLib.LinearEquiv.IsHeringTransitiveLinear p d G₀ := by
  let α : G₀ ≃* G₀' :=
    { toFun := fun g ↦ ⟨(L.symm.trans g.val).trans L, (hconj g.val).mp g.property⟩
      invFun := fun g' ↦ ⟨(L.trans g'.val).trans L.symm, (hconj _).mpr <| by
        have heq : (L.symm.trans ((L.trans g'.val).trans L.symm)).trans L = g'.val := by
          ext v; simp
        rw [heq]; exact g'.property⟩
      left_inv := fun g ↦ Subtype.ext <| _root_.LinearEquiv.ext fun v ↦ by simp
      right_inv := fun g' ↦ Subtype.ext <| _root_.LinearEquiv.ext fun v ↦ by simp
      map_mul' := fun g₁ g₂ ↦ Subtype.ext <| _root_.LinearEquiv.ext fun v ↦ by
        change L (g₁.val (g₂.val (L.symm v))) = L (g₁.val (L.symm (L (g₂.val (L.symm v)))))
        rw [L.symm_apply_apply] }
  have hcard : Nat.card G₀ = Nat.card G₀' := Nat.card_congr α.toEquiv
  have trNormal : ∀ {T : Type} [Group T],
      (∃ N' : Subgroup G₀', N'.Normal ∧ Nonempty (N' ≃* T)) →
      (∃ N : Subgroup G₀, N.Normal ∧ Nonempty (N ≃* T)) := by
    rintro T _ ⟨N', hN', ⟨eN'⟩⟩
    let N : Subgroup G₀ := N'.map α.symm.toMonoidHom
    have hN : N.Normal := map_normal_of_mulEquiv α.symm hN'
    let eN : N ≃* N' :=
      (Subgroup.equivMapOfInjective N' α.symm.toMonoidHom α.symm.injective).symm
    exact ⟨N, hN, ⟨eN.trans eN'⟩⟩
  rcases h' with hInf | hSpor
  · left
    rcases hInf with ⟨e', he'⟩ | ⟨a, f, ha, hf, hd, hdvd, hN'⟩ | ⟨a, f, ha, hf, hd, hdvd, hN'⟩ |
      ⟨hp2, f, hf, hd, hdvd, N', hN', hIso'⟩
    · refine Or.inl ⟨L.trans e', fun g hg ↦ ?_⟩
      have hmem := he' ((L.symm.trans g).trans L) ((hconj g).mp hg)
      have heq : ((L.trans e').symm.trans g).trans (L.trans e') =
          (e'.symm.trans ((L.symm.trans g).trans L)).trans e' := by
        ext v; simp
      rwa [heq]
    · exact Or.inr (Or.inl ⟨a, f, ha, hf, hd, hcard ▸ hdvd, trNormal hN'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, f, ha, hf, hd, hcard ▸ hdvd, trNormal hN'⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨hp2, f, hf, hd, hcard ▸ hdvd, ?_⟩))
      let N : Subgroup G₀ := N'.map α.symm.toMonoidHom
      have hN : N.Normal := map_normal_of_mulEquiv α.symm hN'
      let eN : N ≃* N' :=
        (Subgroup.equivMapOfInjective N' α.symm.toMonoidHom α.symm.injective).symm
      refine ⟨N, hN, hIso'.elim (fun ⟨hf1, ⟨e⟩⟩ ↦ Or.inl ⟨hf1, ⟨eN.trans e⟩⟩)
        (fun ⟨hf2, ⟨e⟩⟩ ↦ Or.inr ⟨hf2, ⟨eN.trans e⟩⟩)⟩
  · right
    rcases hSpor with (⟨hp, hd, hsolv, hdvd⟩ | ⟨hp, hd, hdvd, R', hR', hRcard, hquot⟩) |
      (⟨hp, hd, hdvd, ⟨eC⟩⟩ | ⟨hp, hd, hdvd, ⟨eC⟩⟩ | ⟨hp, hd, hAlt⟩ | ⟨hp, hd, hdvd, ⟨eC⟩⟩ |
        ⟨hp, hd, ⟨eSL⟩⟩)
    · exact Or.inl (Or.inl ⟨hp, hd, isSolvable_of_mulEquiv α hsolv, hcard ▸ hdvd⟩)
    · let R : Subgroup G₀ := R'.map α.symm.toMonoidHom
      have hR : R.Normal := map_normal_of_mulEquiv α.symm hR'
      have hRcard' : Nat.card R = 32 := by
        rw [← hRcard]
        exact (Nat.card_congr
          (Subgroup.equivMapOfInjective R' α.symm.toMonoidHom α.symm.injective).toEquiv).symm
      have hRmap : R.map α.toMonoidHom = R' := by
        ext y
        simp only [R, Subgroup.mem_map]
        exact ⟨fun ⟨x, ⟨z, hz, hzx⟩, hxy⟩ ↦ by
            have : y = z := by rw [← hxy, ← hzx]; exact α.apply_symm_apply z
            rwa [this],
          fun hy ↦ ⟨α.symm y, ⟨y, hy, rfl⟩, α.apply_symm_apply y⟩⟩
      let qEquiv : (G₀ ⧸ R) ≃* (G₀' ⧸ R') := QuotientGroup.congr R R' α hRmap
      refine Or.inl (Or.inr ⟨hp, hd, hcard ▸ hdvd, R, hR, hRcard', ?_⟩)
      rcases hquot with hsolv | hA5 | hS5
      · exact Or.inl (isSolvable_of_mulEquiv α hsolv)
      · obtain ⟨eA5⟩ := hA5; exact Or.inr (Or.inl ⟨qEquiv.trans eA5⟩)
      · obtain ⟨eS5⟩ := hS5; exact Or.inr (Or.inr ⟨qEquiv.trans eS5⟩)
    · exact Or.inr (Or.inl ⟨hp, hd, hcard ▸ hdvd, ⟨(derivedCoreMulEquiv α).trans eC⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hp, hd, hcard ▸ hdvd, ⟨(derivedCoreMulEquiv α).trans eC⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hd,
        hAlt.elim (fun ⟨e⟩ ↦ Or.inl ⟨α.trans e⟩) (fun ⟨e⟩ ↦ Or.inr ⟨α.trans e⟩)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hd, hcard ▸ hdvd,
        ⟨(centerQuotientMulEquiv (derivedCoreMulEquiv α)).trans eC⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hd, ⟨α.trans eSL⟩⟩))))

end AffineSocleAndConjugation

/-! ### Section 4: Unified classification megatheorem and `@[megatheorem_corollary]` consequences -/

section UnifiedClassificationMegatheorem

universe u v

/-- **Complete Action-Level Classification of Finite Doubly Transitive Permutation Groups**
(Cameron–Hering–Liebeck–Praeger): every finite group $G$ acting faithfully and $2$-pretransitively
on a finite set $\Omega$ of cardinality at least $2$ either admits a Hering affine $2$-transitive
decomposition (with $G \cong \mathbb{F}_p^d \rtimes G_0 \le \mathrm{AGL}_d(\mathbb{F}_p)$ and
$G_0 \le \mathrm{GL}_d(\mathbb{F}_p)$ on Hering's infinite or sporadic transitive linear list) or
is an explicit almost simple $2$-transitive permutation action belonging to one of the ten families
of `MulAction.IsAlmostSimpleTwoTransitiveAction` (Cameron Table 7.4).

References:
- P. J. Cameron, *Finite permutation groups and finite simple groups*, Bull. London Math. Soc.
  **13** (1981), no. 1, 1–22, §5 (Theorem 5.3), DOI: `10.1112/blms/13.1.1`.
- P. J. Cameron, *Permutation Groups*, LMS Student Texts 45, Cambridge University Press (1999),
  §7.3–7.4 and Tables 7.3–7.4 (pp. 193–198), ISBN: `978-0-521-65378-7`,
  DOI: `10.1017/CBO9780511623677`.
- C. Hering, *Transitive linear groups and linear groups which contain irreducible subgroups of
  prime order*, Geom. Dedicata **2** (1974), 425–460, DOI: `10.1007/BF00147570`; II, J. Algebra
  **93** (1985), no. 1, 151–164, DOI: `10.1016/0021-8693(85)90179-6`.
- M. W. Liebeck, *The affine permutation groups of rank three*, Proc. London Math. Soc. (3) **54**
  (1987), no. 3, 477–516, Appendix 1, DOI: `10.1112/plms/s3-54.3.477`.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics **163**,
  Springer, New York (1996), §7.7 (pp. 235–245, Tables 7.3–7.4), ISBN: `978-0-387-94599-6`,
  DOI: `10.1007/978-1-4612-0731-3`. -/
megatheorem MulAction.classification_doublyTransitive {G : Type u} {Ω : Type v} [Group G]
    [Finite G] [_root_.MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω] (hΩ : 2 ≤ Nat.card Ω)
    (h2 : _root_.MulAction.IsMultiplyPretransitive G Ω 2) :
    PaperLib.MulAction.HasHeringAffineDecomposition G Ω ∨
      _root_.MulAction.IsAlmostSimpleTwoTransitiveAction G Ω

end UnifiedClassificationMegatheorem

section ClassificationCorollaries

universe u v

/-- **Action-level Cameron–Praeger Classification of Finite Doubly Transitive Permutation Groups**:
every finite group $G$ acting faithfully and $2$-transitively on a finite set $\Omega$ of
cardinality at least $2$ is either affine $2$-transitive
(`PaperLib.MulAction.IsAffineTwoTransitive`, with regular elementary abelian socle $\mathbb{F}_p^d$
and transitive linear stabilizer $G_0 \le \mathrm{GL}_d(\mathbb{F}_p)$) or an explicit almost simple
$2$-transitive permutation action belonging to one of the ten families of
`MulAction.IsAlmostSimpleTwoTransitiveAction` (Cameron Table 7.4).

Proved as a corollary of `PaperLib.MulAction.classification_doublyTransitive`. -/
@[megatheorem_corollary]
theorem MulAction.cameronPraeger_doublyTransitiveAction {G : Type u} {Ω : Type v} [Group G]
    [Finite G] [_root_.MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω] (hΩ : 2 ≤ Nat.card Ω)
    (h2 : _root_.MulAction.IsMultiplyPretransitive G Ω 2) :
    PaperLib.MulAction.IsAffineTwoTransitive G Ω ∨
      _root_.MulAction.IsAlmostSimpleTwoTransitiveAction G Ω :=
  (PaperLib.MulAction.classification_doublyTransitive hΩ h2).elim
    (fun hHering ↦ Or.inl (PaperLib.MulAction.HasHeringAffineDecomposition.isAffineTwoTransitive
      hHering))
    Or.inr

/-- **Cameron–Praeger Classification of Finite Doubly Transitive Permutation Groups**: every finite
group $G$ acting faithfully and $2$-transitively on a finite set $\Omega$ of cardinality at least
$2$ is either affine $2$-transitive (with regular elementary abelian socle $\mathbb{F}_p^d$ and
transitive linear stabilizer $G_0 \le \mathrm{GL}_d(\mathbb{F}_p)$) or almost simple $2$-transitive
with socle–degree pair $(\mathrm{Soc}(G), |\Omega|)$ on the Cameron–Praeger list.

Proved as a corollary of `PaperLib.MulAction.cameronPraeger_doublyTransitiveAction`. -/
@[megatheorem_corollary]
theorem MulAction.cameronPraeger_doublyTransitive {G : Type u} {Ω : Type v} [Group G]
    [Finite G] [_root_.MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω] (hΩ : 2 ≤ Nat.card Ω)
    (h2 : _root_.MulAction.IsMultiplyPretransitive G Ω 2) :
    PaperLib.MulAction.IsAffineTwoTransitive G Ω ∨
      PaperLib.MulAction.IsAlmostSimpleTwoTransitive G Ω :=
  (PaperLib.MulAction.cameronPraeger_doublyTransitiveAction hΩ h2).elim Or.inl fun hAct ↦
    Or.inr (PaperLib.MulAction.isAlmostSimpleTwoTransitive_of_isAlmostSimpleTwoTransitiveAction
      hAct)

/-- **Exclusive-or Cameron–Praeger dichotomy**: every finite faithful $2$-transitive permutation
group of degree at least $2$ is *exclusively* either affine $2$-transitive or almost simple
$2$-transitive. -/
@[megatheorem_corollary]
theorem MulAction.xor_isAffine_isAlmostSimple_of_two_pretransitive {G : Type u} {Ω : Type v}
    [Group G] [Finite G] [_root_.MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω]
    (hΩ : 2 ≤ Nat.card Ω) (h2 : _root_.MulAction.IsMultiplyPretransitive G Ω 2) :
    Xor (PaperLib.MulAction.IsAffineTwoTransitive G Ω)
      (PaperLib.MulAction.IsAlmostSimpleTwoTransitive G Ω) :=
  (PaperLib.MulAction.cameronPraeger_doublyTransitive hΩ h2).elim
    (fun hAff ↦ Or.inl
      ⟨hAff, PaperLib.MulAction.not_isAlmostSimpleTwoTransitive_of_isAffineTwoTransitive hAff⟩)
    (fun hAS ↦ Or.inr
      ⟨hAS, PaperLib.MulAction.not_isAffineTwoTransitive_of_isAlmostSimpleTwoTransitive hAS⟩)

private lemma prime_pow_eq_prime_pow_iff {p d p' d' : ℕ} (hp : p.Prime) (hp' : p'.Prime)
    (hd : 1 ≤ d) (heq : p ^ d = p' ^ d') : p = p' ∧ d = d' := by
  have hpp' : p = p' := by
    have hdvd : p ∣ p' ^ d' := heq ▸ dvd_pow_self p (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hdvd)
  subst hpp'
  exact ⟨rfl, Nat.pow_right_injective hp.two_le heq⟩

private lemma addEquiv_zmod_map_smul {p d : ℕ} [Fact p.Prime]
    (f : (Fin d → ZMod p) ≃+ (Fin d → ZMod p)) (c : ZMod p) (v : Fin d → ZMod p) :
    f (c • v) = c • f v := by
  have hsmul : ∀ w : Fin d → ZMod p, c • w = c.val • w := fun w ↦ funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [hsmul v, hsmul (f v), map_nsmul]

/-- **Hering's Classification of Transitive Linear Groups**: every subgroup
$G_0 \le \mathrm{GL}_d(\mathbb{F}_p)$ ($p$ prime, $d \ge 1$) acting transitively on the nonzero
vectors $\mathbb{F}_p^d \setminus \{0\}$ belongs to one of Hering's infinite families
($\Gamma\mathrm{L}_1(p^d)$, $\mathrm{SL}_a(p^f)$, $\mathrm{Sp}_{2a}(p^f)'$, $G_2(2^f)'$) or to
Hering's finite list of extraspecial-normalizer and exceptional sporadic classes.

References: C. Hering, *Transitive linear groups and linear groups which contain irreducible
subgroups of prime order*, Geom. Dedicata **2** (1974), 425–460; II, J. Algebra **93** (1985),
151–164; M. W. Liebeck, *The affine permutation groups of rank three*, Proc. London Math. Soc. (3)
**54** (1987), Appendix 1. -/
@[megatheorem_corollary]
theorem LinearEquiv.hering_transitiveLinear {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    (G₀ : Subgroup ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)))
    (htrans : ∀ u w : Fin d → ZMod p, u ≠ 0 → w ≠ 0 →
      ∃ g : G₀, (g : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) u = w) :
    LinearEquiv.IsHeringTransitiveLinear p d G₀ := by
  let V := Fin d → ZMod p
  let H := MulAction.affineSemidirectSubgroup (ZMod p) V G₀
  have hp : p.Prime := Fact.out
  let instAct : MulAction H V :=
    { smul := fun h v ↦ h.val v
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have instFaith : FaithfulSMul H V :=
    ⟨fun h ↦ Subtype.ext (AffineEquiv.ext h)⟩
  have instFinH : Finite H :=
    Finite.of_injective (fun h : H ↦ (h.val : V → V))
      (fun _ _ h ↦ Subtype.ext (AffineEquiv.ext (congrFun h)))
  have hcardV : Nat.card V = p ^ d := by
    simp only [V, Nat.card_pi, Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hV2 : 2 ≤ Nat.card V := by
    rw [hcardV]
    exact le_trans (by decide : 2 ≤ 2 ^ 1)
      (le_trans (Nat.pow_le_pow_right (by decide) hd) (Nat.pow_le_pow_left hp.two_le d))
  have h2 : MulAction.IsMultiplyPretransitive H V 2 := by
    rw [MulAction.is_two_pretransitive_iff]
    intro x₁ x₂ y₁ y₂ hx hy
    obtain ⟨g₀, hg₀⟩ := htrans (x₂ - x₁) (y₂ - y₁) (sub_ne_zero.mpr hx.symm)
      (sub_ne_zero.mpr hy.symm)
    let h : H := MulAction.affineSemidirectMulEquiv (ZMod p) V G₀
      ⟨Multiplicative.ofAdd (y₁ - (g₀ : V ≃ₗ[ZMod p] V) x₁), g₀⟩
    refine ⟨h, ?_, ?_⟩
    · change (y₁ - (g₀ : V ≃ₗ[ZMod p] V) x₁) + (g₀ : V ≃ₗ[ZMod p] V) x₁ = y₁
      exact sub_add_cancel y₁ _
    · change (y₁ - (g₀ : V ≃ₗ[ZMod p] V) x₁) + (g₀ : V ≃ₗ[ZMod p] V) x₂ = y₂
      have hlin : (g₀ : V ≃ₗ[ZMod p] V) x₂ - (g₀ : V ≃ₗ[ZMod p] V) x₁ = y₂ - y₁ := by
        rw [← map_sub]; exact hg₀
      calc (y₁ - (g₀ : V ≃ₗ[ZMod p] V) x₁) + (g₀ : V ≃ₗ[ZMod p] V) x₂
        _ = y₁ + ((g₀ : V ≃ₗ[ZMod p] V) x₂ - (g₀ : V ≃ₗ[ZMod p] V) x₁) := by abel
        _ = y₁ + (y₂ - y₁) := by rw [hlin]
        _ = y₂ := add_sub_cancel y₁ y₂
  have hsocH : Subgroup.socle H = (AffineEquiv.constVAddHom (ZMod p) V).range.subgroupOf H :=
    PaperLib.MulAction.socle_affineSemidirectSubgroup_eq_translations hp hd G₀ htrans
  rcases PaperLib.MulAction.classification_doublyTransitive hV2 h2 with hHering | hAS
  · obtain ⟨p', d', hp', G₀', _, hcard', htrans', hHering', φ, e, heq⟩ := hHering
    obtain ⟨rfl, rfl⟩ := prime_pow_eq_prime_pow_iff hp hp' hd (hcardV.symm.trans hcard')
    let H' := MulAction.affineSemidirectSubgroup (ZMod p) V G₀'
    let t₀ : H' := ⟨AffineEquiv.constVAdd (ZMod p) V (-e 0),
      PaperLib.affineSemidirectSubgroup_constVAdd_mem G₀' (-e 0)⟩
    let φ₁ : H ≃* H' := φ.trans (MulAut.conj t₀)
    let e₁ : V ≃ V := e.trans (Equiv.addLeft (-e 0))
    have he₁0 : e₁ 0 = 0 := neg_add_cancel (e 0)
    have heq₁ : ∀ (h : H) (v : V), e₁ (h • v) = (φ₁ h).val (e₁ v) := fun h v ↦ by
      change -e 0 + e (h • v) = t₀.val ((φ h).val (t₀.val.symm (-e 0 + e v)))
      have hsymm : t₀.val.symm (-e 0 + e v) = e v :=
        t₀.val.injective (by
          rw [AffineEquiv.apply_symm_apply]
          rfl)
      rw [hsymm, ← heq h v]
      rfl
    have hsocH' : Subgroup.socle H' = (AffineEquiv.constVAddHom (ZMod p) V).range.subgroupOf H' :=
      PaperLib.MulAction.socle_affineSemidirectSubgroup_eq_translations hp hd G₀' htrans'
    have hadd : ∀ u v : V, e₁ (u + v) = e₁ u + e₁ v := fun u v ↦ by
      let τu : H := ⟨AffineEquiv.constVAdd (ZMod p) V u,
        PaperLib.affineSemidirectSubgroup_constVAdd_mem G₀ u⟩
      have hτuSoc : τu ∈ Subgroup.socle H := by rw [hsocH]; exact ⟨Multiplicative.ofAdd u, rfl⟩
      have hφτ : φ₁ τu ∈ Subgroup.socle H' := by rw [← φ₁.map_socle]; exact ⟨τu, hτuSoc, rfl⟩
      rw [hsocH'] at hφτ
      obtain ⟨w, hw⟩ := hφτ
      have hw_eq : (φ₁ τu).val = AffineEquiv.constVAdd (ZMod p) V w.toAdd := hw.symm
      have hw_val : w.toAdd = e₁ u := by
        have h0 := heq₁ τu 0
        rw [he₁0, hw_eq] at h0
        change e₁ (u + 0) = w.toAdd + 0 at h0
        simpa only [add_zero] using h0.symm
      have huv := heq₁ τu v
      rw [hw_eq, hw_val] at huv
      exact huv
    let eAdd : V ≃+ V := { e₁ with map_add' := hadd }
    let L : V ≃ₗ[ZMod p] V :=
      { eAdd with map_smul' := fun c v ↦ addEquiv_zmod_map_smul eAdd c v }
    have hconj : ∀ g : V ≃ₗ[ZMod p] V, g ∈ G₀ ↔ (L.symm.trans g).trans L ∈ G₀' := fun g ↦ by
      constructor
      · intro hg
        let h : H := MulAction.affineSemidirectMulEquiv (ZMod p) V G₀ ⟨1, ⟨g, hg⟩⟩
        have hφ0 : (φ₁ h).val 0 = 0 := by
          have h0 := heq₁ h 0
          rw [he₁0] at h0
          change e₁ (0 + g 0) = (φ₁ h).val 0 at h0
          rw [map_zero, add_zero, he₁0] at h0
          exact h0.symm
        have hlin_eq : (L.symm.trans g).trans L = (φ₁ h).val.linear := by
          apply LinearEquiv.ext
          intro v
          have hv := heq₁ h (L.symm v)
          have hL : ∀ x : V, e₁ x = L x := fun _ ↦ rfl
          rw [hL, hL, L.apply_symm_apply,
            PaperLib.affineSemidirectSubgroup_apply_eq_add_linear (φ₁ h).val v, hφ0, zero_add] at hv
          change L (0 + g (L.symm v)) = (φ₁ h).val.linear v at hv
          rwa [zero_add] at hv
        rw [hlin_eq]
        exact MulAction.mem_affineSemidirectSubgroup_iff_linear_mem.mp (φ₁ h).property
      · intro hg'
        let h' : H' := MulAction.affineSemidirectMulEquiv (ZMod p) V G₀'
          ⟨1, ⟨(L.symm.trans g).trans L, hg'⟩⟩
        let h : H := φ₁.symm h'
        have hhv : ∀ v : V, h.val v = g v := fun v ↦ L.injective <| by
          have hv := heq₁ h v
          rw [φ₁.apply_symm_apply] at hv
          change L (h.val v) = 0 + L (g (L.symm (L v))) at hv
          simpa only [zero_add, L.symm_apply_apply] using hv
        have hlin_eq : g = h.val.linear := by
          apply LinearEquiv.ext
          intro v
          have h0 : h.val 0 = 0 := by rw [hhv 0, map_zero]
          have hv := PaperLib.affineSemidirectSubgroup_apply_eq_add_linear h.val v
          rw [h0, zero_add, hhv v] at hv
          exact hv
        rw [hlin_eq]
        exact MulAction.mem_affineSemidirectSubgroup_iff_linear_mem.mp h.property
    exact PaperLib.LinearEquiv.IsHeringTransitiveLinear.of_conj L hconj hHering'
  · exfalso
    have hcomm : IsMulCommutative (Subgroup.socle H) := .of_comm fun a b ↦ by
      have ha : a.val ∈ (AffineEquiv.constVAddHom (ZMod p) V).range.subgroupOf H :=
          hsocH ▸ a.property
      have hb : b.val ∈ (AffineEquiv.constVAddHom (ZMod p) V).range.subgroupOf H :=
          hsocH ▸ b.property
      obtain ⟨va, hva⟩ := ha
      obtain ⟨vb, hvb⟩ := hb
      apply Subtype.ext
      apply Subtype.ext
      apply AffineEquiv.ext
      intro x
      have ha_eq : a.val.val = AffineEquiv.constVAdd (ZMod p) V va.toAdd := hva.symm
      have hb_eq : b.val.val = AffineEquiv.constVAdd (ZMod p) V vb.toAdd := hvb.symm
      change a.val.val (b.val.val x) = b.val.val (a.val.val x)
      rw [ha_eq, hb_eq]
      change va.toAdd + (vb.toAdd + x) = vb.toAdd + (va.toAdd + x)
      abel
    exact (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp
      ((MulAction.isAlmostSimpleTwoTransitiveAction_iff _ _).mp
        hAS).2.2.2.1).isNonabelianSimple.not_isMulCommutative hcomm

/-- Every affine $2$-transitive permutation group has its linear stabilizer in Hering's list. -/
@[megatheorem_corollary]
theorem MulAction.hering_affineTwoTransitive {G : Type u} {Ω : Type v} [Group G]
    [_root_.MulAction G Ω] (hAff : PaperLib.MulAction.IsAffineTwoTransitive G Ω) :
    PaperLib.MulAction.HasHeringAffineDecomposition G Ω := by
  obtain ⟨p, d, G₀, hp, hd, hcard, _, _, _, htrans, φ, e, heq, _⟩ := hAff
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, d, hp, G₀, hd, hcard, htrans, LinearEquiv.hering_transitiveLinear hd G₀ htrans,
    ⟨φ, e, heq⟩⟩

end ClassificationCorollaries

/-! ### Section 5: Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness
counterexamples -/

section StandardAxiomsWitnesses

private lemma addLeft_mem_alternatingGroup_zmod3 (a : ZMod 3) :
    Equiv.addLeft a ∈ alternatingGroup (ZMod 3) := by
  rw [Equiv.Perm.mem_alternatingGroup]; revert a; decide

private lemma perm_zmod3_apply_eq (τ : Equiv.Perm (ZMod 3)) (x : ZMod 3) :
    τ x = τ 0 + (τ 1 - τ 0) * x := by revert τ x; decide

/-- The socle of $\mathrm{Sym}(\mathbb{Z}/3\mathbb{Z})$ is the alternating group
$A(\mathbb{Z}/3\mathbb{Z})$. -/
@[simp]
theorem Subgroup.socle_perm_zmod_three :
    Subgroup.socle (Equiv.Perm (ZMod 3)) = alternatingGroup (ZMod 3) := by
  let f : Fin 3 ≃ ZMod 3 := (ZMod.finEquiv 3).toEquiv
  let e : Equiv.Perm (Fin 3) ≃* Equiv.Perm (ZMod 3) :=
    { Equiv.permCongr f with map_mul' := fun _ _ ↦ Equiv.permCongr_mul _ _ _ }
  have hsoc := e.map_socle
  rw [Subgroup.socle_perm_fin_three] at hsoc; rw [← hsoc]
  ext σ; simp only [Subgroup.mem_map, Equiv.Perm.mem_alternatingGroup]
  refine ⟨fun ⟨τ, hτ, hστ⟩ ↦ ?_, fun hσ ↦ ⟨e.symm σ, ?_, e.apply_symm_apply σ⟩⟩
  · rw [← hστ]; change Equiv.Perm.sign (Equiv.permCongr f τ) = 1; rwa [Equiv.Perm.sign_permCongr]
  · change Equiv.Perm.sign (Equiv.permCongr f.symm σ) = 1; rwa [Equiv.Perm.sign_permCongr]

private def permZMod3LinearPart (σ : Equiv.Perm (ZMod 3)) :
    (Fin 1 → ZMod 3) ≃ₗ[ZMod 3] (Fin 1 → ZMod 3) where
  toFun v _ := (σ 1 - σ 0) * v 0
  map_add' _ _ := by ext i; fin_cases i; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by
    ext i; fin_cases i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  invFun v _ := (σ 1 - σ 0)⁻¹ * v 0
  left_inv v := by
    have hu : IsUnit (σ 1 - σ 0) := by revert σ; decide
    ext i; fin_cases i; exact hu.inv_mul_cancel_left (v 0)
  right_inv v := by
    have hu : IsUnit (σ 1 - σ 0) := by revert σ; decide
    ext i; fin_cases i; exact hu.mul_inv_cancel_left (v 0)

private def permZMod3EquivAffine :
    Equiv.Perm (ZMod 3) ≃* MulAction.affineSemidirectSubgroup (ZMod 3) (Fin 1 → ZMod 3) ⊤ where
  toFun σ :=
    ⟨AffineEquiv.constVAdd (ZMod 3) (Fin 1 → ZMod 3) (fun _ ↦ σ 0) *
        (permZMod3LinearPart σ).toAffineEquiv,
      MulAction.mem_affineSemidirectSubgroup_iff_linear_mem.mpr (Subgroup.mem_top _)⟩
  invFun f :=
    (Equiv.funUnique (Fin 1) (ZMod 3)).symm.trans
      (f.val.toEquiv.trans (Equiv.funUnique (Fin 1) (ZMod 3)))
  left_inv σ := Equiv.ext fun x ↦ (perm_zmod3_apply_eq σ x).symm
  right_inv f := Subtype.ext <| AffineEquiv.ext fun v ↦ funext fun i ↦ by
    fin_cases i
    have h0 : uniqueElim (0 : ZMod 3) = (0 : Fin 1 → ZMod 3) := by ext j; fin_cases j; rfl
    have h1 : uniqueElim (1 : ZMod 3) = (1 : Fin 1 → ZMod 3) := by ext j; fin_cases j; rfl
    have hv : v = v 0 • (1 : Fin 1 → ZMod 3) := by ext j; fin_cases j; simp
    have hlin : ∀ w : Fin 1 → ZMod 3, f.val w = f.val 0 + f.val.linear w := fun w ↦ by
      simpa only [vadd_eq_add, add_zero, add_comm] using f.val.map_vadd 0 w
    change (f.val (uniqueElim 0)) 0 + ((f.val (uniqueElim 1)) 0 - (f.val (uniqueElim 0)) 0) * v 0 =
      (f.val v) 0
    rw [h0, h1, hlin 1, hlin v, hv, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring
  map_mul' σ τ := Subtype.ext <| AffineEquiv.ext fun v ↦ funext fun i ↦ by
    fin_cases i
    change σ (τ 0) + (σ (τ 1) - σ (τ 0)) * v 0 = σ 0 + (σ 1 - σ 0) * (τ 0 + (τ 1 - τ 0) * v 0)
    rw [perm_zmod3_apply_eq σ (τ 0), perm_zmod3_apply_eq σ (τ 1)]; ring

/-- Under standard Lean axioms, witness: $\mathrm{Sym}(\mathbb{Z}/3\mathbb{Z})$ acting on
$\mathbb{Z}/3\mathbb{Z}$ is
an affine $2$-transitive action ($p = 3$, $d = 1$). -/
theorem MulAction.isAffineTwoTransitive_perm_zmod_three :
    MulAction.IsAffineTwoTransitive (Equiv.Perm (ZMod 3)) (ZMod 3) := by
  let V := Fin 1 → ZMod 3; let G₀ : Subgroup (V ≃ₗ[ZMod 3] V) := ⊤
  refine ⟨3, 1, G₀, Nat.prime_three, le_rfl,
    by simp only [Nat.card_eq_fintype_card, ZMod.card, pow_one], ?_, ?_, ?_, ?_, ?_⟩
  · rw [Subgroup.socle_perm_zmod_three]
    exact ⟨fun x y ↦ ⟨⟨Equiv.addLeft (y - x), addLeft_mem_alternatingGroup_zmod3 (y - x)⟩, by
      simp only [Subgroup.mk_smul, Equiv.Perm.smul_def, Equiv.coe_addLeft, sub_add_cancel]⟩⟩
  · rw [Subgroup.socle_perm_zmod_three]; intro ω; rw [eq_bot_iff]; rintro ⟨σ, hσ⟩ hfix
    have h0 : ∀ (τ : Equiv.Perm (ZMod 3)) (z : ZMod 3), Equiv.Perm.sign τ = 1 → τ z = z → τ = 1 :=
      by decide
    exact Subgroup.mem_bot.mpr (Subtype.ext (h0 σ ω (Equiv.Perm.mem_alternatingGroup.mp hσ) hfix))
  · rw [Subgroup.socle_perm_zmod_three]
    have hall : ∀ τ : Equiv.Perm (ZMod 3), Equiv.Perm.sign τ = 1 → ∀ y : ZMod 3, τ y = τ 0 + y :=
      by decide
    refine ⟨{ toFun := fun g ↦ Multiplicative.ofAdd (fun _ ↦ g.val 0)
              invFun := fun v ↦ ⟨Equiv.addLeft (v.toAdd 0),
                addLeft_mem_alternatingGroup_zmod3 (v.toAdd 0)⟩
              left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| Equiv.ext fun x ↦
                (hall σ (Equiv.Perm.mem_alternatingGroup.mp hσ) x).symm
              right_inv := fun v ↦ Multiplicative.toAdd.injective <| funext fun i ↦ by
                fin_cases i; simp only [Fin.zero_eta, toAdd_ofAdd, Equiv.coe_addLeft, add_zero]
              map_mul' := fun ⟨σ, hσ⟩ ⟨τ, _⟩ ↦ Multiplicative.toAdd.injective <| funext fun i ↦ by
                fin_cases i
                simpa only [Fin.zero_eta, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
                  toAdd_mul, toAdd_ofAdd, Pi.add_apply] using
                  hall σ (Equiv.Perm.mem_alternatingGroup.mp hσ) (τ 0) }⟩
  · intro u w hu hw
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (funext fun i ↦ by fin_cases i; exact h0)
    have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (funext fun i ↦ by fin_cases i; exact h0)
    have hunit : IsUnit (w 0 * (u 0)⁻¹) := IsUnit.mul (Ne.isUnit hw0) (IsUnit.inv (Ne.isUnit hu0))
    refine ⟨⟨DistribMulAction.toLinearEquiv (ZMod 3) V hunit.unit, Subgroup.mem_top _⟩, ?_⟩
    ext i; fin_cases i
    rw [Fin.zero_eta, Subtype.coe_mk, DistribMulAction.toLinearEquiv_apply, Pi.smul_apply,
      Units.smul_def, IsUnit.unit_spec, smul_eq_mul, inv_mul_cancel_right₀ hu0]
  · refine ⟨permZMod3EquivAffine, (Equiv.funUnique (Fin 1) (ZMod 3)).symm, fun σ ω ↦ by
        ext i; fin_cases i; exact perm_zmod3_apply_eq σ ω, ?_⟩
    rw [Subgroup.socle_perm_zmod_three]; ext ⟨f, hf⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MonoidHom.mem_range,
      AffineEquiv.constVAddHom_apply]
    refine ⟨fun ⟨σ, hσ, hφ⟩ ↦ ⟨Multiplicative.ofAdd (fun _ ↦ σ 0), ?_⟩,
      fun ⟨v, hv⟩ ↦ ⟨Equiv.addLeft (v.toAdd 0), addLeft_mem_alternatingGroup_zmod3 (v.toAdd 0),
        Subtype.ext ?_⟩⟩
    · have hdiff : ∀ τ : Equiv.Perm (ZMod 3), Equiv.Perm.sign τ = 1 → τ 1 - τ 0 = 1 := by decide
      have hf_eq : f = (permZMod3EquivAffine σ).val := (congrArg Subtype.val hφ).symm
      rw [hf_eq]; apply AffineEquiv.ext; intro x; ext i; fin_cases i
      change σ 0 + x 0 = σ 0 + (σ 1 - σ 0) * x 0
      rw [hdiff σ (Equiv.Perm.mem_alternatingGroup.mp hσ), one_mul]
    · simp only [← hv]; apply AffineEquiv.ext; intro x; ext i; fin_cases i
      change (v.toAdd 0 + 0) + (v.toAdd 0 + 1 - (v.toAdd 0 + 0)) * x 0 = v.toAdd 0 + x 0; ring

/-- Base case (under standard Lean axioms) 1 for
`PaperLib.MulAction.cameronPraeger_doublyTransitive`:
$\mathrm{Sym}(\mathbb{Z}/3\mathbb{Z})$ acting on $\mathbb{Z}/3\mathbb{Z}$ is finite, faithful,
$2$-transitive of degree $3 \ge 2$, affine $2$-transitive, and not almost simple $2$-transitive. -/
theorem MulAction.cameronPraeger_baseCase_perm_zmod_three :
    2 ≤ Nat.card (ZMod 3) ∧ MulAction.IsMultiplyPretransitive (Equiv.Perm (ZMod 3)) (ZMod 3) 2 ∧
      MulAction.IsAffineTwoTransitive (Equiv.Perm (ZMod 3)) (ZMod 3) ∧
      ¬ MulAction.IsAlmostSimpleTwoTransitive (Equiv.Perm (ZMod 3)) (ZMod 3) := by
  have hAff := MulAction.isAffineTwoTransitive_perm_zmod_three
  exact ⟨by rw [Nat.card_zmod]; omega, Equiv.Perm.isMultiplyPretransitive (ZMod 3) 2, hAff,
    MulAction.not_isAlmostSimpleTwoTransitive_of_isAffineTwoTransitive hAff⟩

/-- Under standard Lean axioms, positive witness: $(A_5, 5)$ belongs to
`MulAction.IsAlmostSimpleTwoTransitivePair`. -/
theorem MulAction.isAlmostSimpleTwoTransitivePair_alternatingGroup_fin_five :
    MulAction.IsAlmostSimpleTwoTransitivePair (alternatingGroup (Fin 5)) 5 :=
  Or.inl ⟨le_rfl, ⟨MulEquiv.refl _⟩⟩

/-- Under standard Lean axioms, negative witness: $(\mathbb{Z}/2\mathbb{Z}, 2)$ does not belong to
`MulAction.IsAlmostSimpleTwoTransitivePair`. -/
theorem MulAction.not_isAlmostSimpleTwoTransitivePair_zmod_two_two :
    ¬ MulAction.IsAlmostSimpleTwoTransitivePair (Multiplicative (ZMod 2)) 2 := fun h ↦ by
  have := MulAction.five_le_of_isAlmostSimpleTwoTransitivePair h; omega

/-- Under standard Lean axioms, witness: $A_5$ acting naturally on `Fin 5` is almost simple
$2$-transitive. -/
theorem MulAction.isAlmostSimpleTwoTransitive_alternatingGroup_fin_five :
    MulAction.IsAlmostSimpleTwoTransitive (alternatingGroup (Fin 5)) (Fin 5) := by
  have : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin 5)) (Fin 5) 3 := by
    simpa only [Nat.card_fin] using alternatingGroup.isMultiplyPretransitive (Fin 5)
  have h2 : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin 5)) (Fin 5) 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := 3) (by omega) (by simp only [Nat.card_fin]; omega)
  refine ⟨inferInstance, inferInstance, h2, inferInstance, ?_, fun h28 _ ↦ by simp at h28⟩
  rw [Nat.card_fin, Subgroup.socle_alternatingGroup_fin_five]
  exact (PaperLib.MulEquiv.isAlmostSimpleTwoTransitivePair_iff Subgroup.topEquiv 5).mpr
    MulAction.isAlmostSimpleTwoTransitivePair_alternatingGroup_fin_five

/-- Base case (under standard Lean axioms) 2 for
`PaperLib.MulAction.cameronPraeger_doublyTransitive`:
$A_5$ acting on `Fin 5` is finite, faithful, $2$-transitive of degree $5 \ge 2$, almost simple
$2$-transitive, and not affine $2$-transitive. -/
theorem MulAction.cameronPraeger_baseCase_alternatingGroup_fin_five :
    2 ≤ Nat.card (Fin 5) ∧ MulAction.IsMultiplyPretransitive (alternatingGroup (Fin 5)) (Fin 5) 2 ∧
      MulAction.IsAlmostSimpleTwoTransitive (alternatingGroup (Fin 5)) (Fin 5) ∧
      ¬ MulAction.IsAffineTwoTransitive (alternatingGroup (Fin 5)) (Fin 5) := by
  have hAS := MulAction.isAlmostSimpleTwoTransitive_alternatingGroup_fin_five
  exact ⟨by rw [Nat.card_fin]; omega, hAS.2.2.1, hAS,
    MulAction.not_isAffineTwoTransitive_of_isAlmostSimpleTwoTransitive hAS⟩

private def addLeftHomZMod4 : Multiplicative (ZMod 4) →* Equiv.Perm (ZMod 4) where
  toFun a := Equiv.addLeft a.toAdd
  map_one' := Equiv.ext fun x ↦ zero_add x
  map_mul' a b := Equiv.ext fun x ↦ add_assoc a.toAdd b.toAdd x

private lemma zpow_addLeft_one_zmod4 (k : ℤ) :
    (Equiv.addLeft (1 : ZMod 4)) ^ k = Equiv.addLeft (k : ZMod 4) := by
  have h := map_zpow addLeftHomZMod4 (Multiplicative.ofAdd (1 : ZMod 4)) k
  simpa only [addLeftHomZMod4, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_zpow,
    zsmul_eq_mul, mul_one] using h.symm

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for dropping $2$-transitivity
to $1$-transitivity in `PaperLib.MulAction.cameronPraeger_doublyTransitive`: the cyclic translation
subgroup $C_4 = \langle x \mapsto x + 1 \rangle \le \mathrm{Sym}(\mathbb{Z}/4\mathbb{Z})$ is
finite, faithful, and $1$-transitive on $\mathbb{Z}/4\mathbb{Z}$ ($|\mathbb{Z}/4\mathbb{Z}| = 4
\ge 2$), is not $2$-transitive, and satisfies neither `MulAction.IsAffineTwoTransitive` (it has an
element of order $4$, incompatible with $\mathrm{Soc}(C_4) \cong \mathbb{F}_2^2$ of order $4$) nor
`MulAction.IsAlmostSimpleTwoTransitive` (it is commutative). -/
theorem MulAction.cameronPraeger_sharpness_zpowers_addLeft_zmod_four :
    let C₄ : Subgroup (Equiv.Perm (ZMod 4)) := Subgroup.zpowers (Equiv.addLeft (1 : ZMod 4))
    2 ≤ Nat.card (ZMod 4) ∧ MulAction.IsPretransitive C₄ (ZMod 4) ∧
      ¬ MulAction.IsMultiplyPretransitive C₄ (ZMod 4) 2 ∧
      ¬ MulAction.IsAffineTwoTransitive C₄ (ZMod 4) ∧
      ¬ MulAction.IsAlmostSimpleTwoTransitive C₄ (ZMod 4) := by
  intro C₄
  have hmem : ∀ a : ZMod 4, Equiv.addLeft a ∈ C₄ := fun a ↦
    Subgroup.mem_zpowers_iff.mpr ⟨(a.val : ℤ), by
      rw [zpow_addLeft_one_zmod4, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  have hC4_eq : ∀ g ∈ C₄, g = Equiv.addLeft (g 0) := fun g hg ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg; rw [zpow_addLeft_one_zmod4]; simp
  let eC4 : Multiplicative (ZMod 4) ≃* C₄ :=
    { toFun := fun a ↦ ⟨Equiv.addLeft a.toAdd, hmem a.toAdd⟩
      invFun := fun g ↦ Multiplicative.ofAdd (g.val 0)
      left_inv := fun a ↦ Multiplicative.toAdd.injective (by simp)
      right_inv := fun g ↦ Subtype.ext (hC4_eq g.val g.property).symm
      map_mul' := fun a b ↦ Subtype.ext (map_mul addLeftHomZMod4 a b) }
  have htrans : MulAction.IsPretransitive C₄ (ZMod 4) :=
    ⟨fun x y ↦ ⟨⟨Equiv.addLeft (y - x), hmem (y - x)⟩, by
      simp only [Subgroup.mk_smul, Equiv.Perm.smul_def, Equiv.coe_addLeft, sub_add_cancel]⟩⟩
  have hnot2 : ¬ MulAction.IsMultiplyPretransitive C₄ (ZMod 4) 2 := fun h2 ↦ by
    obtain ⟨⟨g, hg⟩, h0, h1⟩ := (MulAction.is_two_pretransitive_iff.mp h2)
      (by decide : (0 : ZMod 4) ≠ 1) (by decide : (0 : ZMod 4) ≠ 2)
    have h0' : g 0 = 0 := h0; have h1' : g 1 = 2 := h1
    rw [hC4_eq g hg, h0'] at h1'; revert h1'; decide
  have hnotAS : ¬ MulAction.IsAlmostSimpleTwoTransitive C₄ (ZMod 4) := fun hAS ↦
    (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp
      hAS.2.2.2.1).isNonabelianSimple.not_isMulCommutative inferInstance
  have hnotAff : ¬ MulAction.IsAffineTwoTransitive C₄ (ZMod 4) := fun hAff ↦ by
    obtain ⟨p, d, _, hp, hd, hcardΩ, _, _, ⟨eSoc⟩, _, _⟩ := hAff
    have h4eq : p ^ d = 4 := by rw [← hcardΩ, Nat.card_zmod]
    have hp2 : p = 2 := by
      have hdvd : p ∣ 2 ^ 2 := by change p ∣ 4; rw [← h4eq]; exact dvd_pow_self p (by omega)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)
    subst hp2
    have hcardSoc : Nat.card (Subgroup.socle C₄) = 4 := by
      rw [Nat.card_congr eSoc.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_pi]
      simpa only [Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h4eq
    have hcardC4 : Nat.card C₄ = 4 := by
      rw [← Nat.card_congr eC4.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have htop : Subgroup.socle C₄ = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (hcardSoc.trans hcardC4.symm)
    let g1 : Subgroup.socle C₄ :=
      ⟨⟨Equiv.addLeft (1 : ZMod 4), hmem 1⟩, htop.symm ▸ Subgroup.mem_top _⟩
    have hsq : g1 * g1 = 1 := eSoc.injective <| Multiplicative.toAdd.injective <| funext fun i ↦ by
      simp only [map_mul, map_one, toAdd_mul, toAdd_one, Pi.add_apply, Pi.zero_apply]
      generalize (eSoc g1).toAdd i = z; fin_cases z <;> rfl
    have h0 : (Equiv.addLeft (1 : ZMod 4) * Equiv.addLeft (1 : ZMod 4)) 0 =
        (1 : Equiv.Perm (ZMod 4)) 0 :=
      DFunLike.congr_fun (congrArg (fun x : Subgroup.socle C₄ ↦ x.val.val) hsq) 0
    revert h0; decide
  exact ⟨by rw [Nat.card_zmod]; omega, htrans, hnot2, hnotAff, hnotAS⟩

/-- Base case (under standard Lean axioms) for Hering's classification in dimension $1$: for every
prime $p$, every subgroup $G_0 \le \mathrm{GL}_1(\mathbb{F}_p)$ belongs to the
$\Gamma\mathrm{L}_1(\mathbb{F}_p)$ infinite family. -/
theorem LinearEquiv.isHeringInfiniteFamily_dim_one (p : ℕ) [Fact p.Prime]
    (G₀ : Subgroup ((Fin 1 → ZMod p) ≃ₗ[ZMod p] (Fin 1 → ZMod p))) :
    LinearEquiv.IsHeringInfiniteFamily p 1 G₀ :=
  Or.inl ⟨(LinearEquiv.funUnique (Fin 1) (ZMod p) (ZMod p)).trans
      (GaloisField.equivZmodP p).symm.toLinearEquiv,
    fun _ _ ↦ by rw [LinearEquiv.semilinearOne_galoisField_one_eq_top]; exact Subgroup.mem_top _⟩

/-- Base case (under standard Lean axioms) 1 for `PaperLib.LinearEquiv.hering_transitiveLinear`:
$\mathrm{GL}_1(\mathbb{F}_3)$ acts transitively on $\mathbb{F}_3^1 \setminus \{0\}$ and
satisfies `LinearEquiv.IsHeringTransitiveLinear 3 1 ⊤`. -/
theorem LinearEquiv.hering_baseCase_top_three_one :
    (∀ u w : Fin 1 → ZMod 3, u ≠ 0 → w ≠ 0 →
      ∃ g : (⊤ : Subgroup ((Fin 1 → ZMod 3) ≃ₗ[ZMod 3] (Fin 1 → ZMod 3))),
        (g : (Fin 1 → ZMod 3) ≃ₗ[ZMod 3] (Fin 1 → ZMod 3)) u = w) ∧
      LinearEquiv.IsHeringTransitiveLinear 3 1 ⊤ := by
  refine ⟨fun u w hu hw ↦ ?_, Or.inl (LinearEquiv.isHeringInfiniteFamily_dim_one 3 ⊤)⟩
  have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (funext fun i ↦ by fin_cases i; exact h0)
  have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (funext fun i ↦ by fin_cases i; exact h0)
  have hunit : IsUnit (w 0 * (u 0)⁻¹) := IsUnit.mul (Ne.isUnit hw0) (IsUnit.inv (Ne.isUnit hu0))
  refine ⟨⟨DistribMulAction.toLinearEquiv (ZMod 3) (Fin 1 → ZMod 3) hunit.unit,
    Subgroup.mem_top _⟩, ?_⟩
  ext i; fin_cases i
  rw [Fin.zero_eta, Subtype.coe_mk, DistribMulAction.toLinearEquiv_apply, Pi.smul_apply,
    Units.smul_def, IsUnit.unit_spec, smul_eq_mul, inv_mul_cancel_right₀ hu0]

private noncomputable def linearEquivToGLFinTwoZModTwo :
    ((Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)) ≃* GL (Fin 2) (ZMod 2) :=
  let B := Pi.basisFun (ZMod 2) (Fin 2)
  { toFun := fun f ↦
      ⟨LinearMap.toMatrix B B f.toLinearMap, LinearMap.toMatrix B B f.symm.toLinearMap,
        by rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id],
        by rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]⟩
    invFun := fun g ↦ LinearEquiv.ofLinearMap (Matrix.toLin B B g.val) (Matrix.toLin B B g⁻¹.val)
      (by rw [← Matrix.toLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.toLin_one])
      (by rw [← Matrix.toLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.toLin_one])
    left_inv := fun _ ↦ LinearEquiv.ext fun _ ↦ by
      simp only [LinearEquiv.coe_ofLinearMap, Matrix.toLin_toMatrix]; rfl
    right_inv := fun _ ↦ Units.ext <| by
      simp only [LinearEquiv.toLinearMap_ofLinearMap, LinearMap.toMatrix_toLin]
    map_mul' := fun f₁ f₂ ↦ Units.ext <|
      LinearMap.toMatrix_comp B B B f₁.toLinearMap f₂.toLinearMap }

/-- Base case (under standard Lean axioms) 2 for `PaperLib.LinearEquiv.hering_transitiveLinear`
(witnessing the $\mathrm{SL}_a(\mathbb{F}_{p^f})$ infinite family): $\mathrm{GL}_2(\mathbb{F}_2)$
acts transitively on $\mathbb{F}_2^2 \setminus \{0\}$ and satisfies
`LinearEquiv.IsHeringTransitiveLinear 2 2 ⊤`. -/
theorem LinearEquiv.hering_baseCase_top_two_two :
    (∀ u w : Fin 2 → ZMod 2, u ≠ 0 → w ≠ 0 →
      ∃ g : (⊤ : Subgroup ((Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2))),
        (g : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)) u = w) ∧
      LinearEquiv.IsHeringTransitiveLinear 2 2 ⊤ := by
  let eGL : ((Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)) ≃* GL (Fin 2) (GaloisField 2 1) :=
    linearEquivToGLFinTwoZModTwo.trans
      (Units.mapEquiv ((GaloisField.equivZmodP 2).symm.toRingEquiv.mapMatrix).toMulEquiv)
  constructor
  · intro u w hu hw
    have h : ∀ x y : Fin 2 → ZMod 2, x ≠ 0 → y ≠ 0 → ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 2),
        A * B = 1 ∧ B * A = 1 ∧ Matrix.mulVec A x = y := by decide
    obtain ⟨A, B, hAB, hBA, hAu⟩ := h u w hu hw
    refine ⟨⟨linearEquivToGLFinTwoZModTwo.symm ⟨A, B, hAB, hBA⟩, Subgroup.mem_top _⟩, ?_⟩
    change Matrix.mulVecLin A u = w
    rwa [Matrix.mulVecLin_apply]
  · refine Or.inl (Or.inr (Or.inl ⟨2, 1, le_rfl, le_rfl, rfl, ?_, ⊤, inferInstance, ?_⟩))
    · rw [Subgroup.card_top, Nat.card_congr eGL.toEquiv, mul_one]
    · have hbij : Function.Bijective (Matrix.SpecialLinearGroup.mapGL (GaloisField 2 1) :
            Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 1) →*
              GL (Fin 2) (GaloisField 2 1)) := by
        refine ⟨fun _ _ h ↦ Subtype.ext (Units.ext_iff.mp h), fun g ↦ ?_⟩
        let ψ := Units.mapEquiv (GaloisField.equivZmodP 2).toRingEquiv.toMulEquiv
        let uGF : (GaloisField 2 1)ˣ := Matrix.GeneralLinearGroup.det g
        have hne : (ψ uGF).val ≠ 0 := (ψ uGF).ne_zero
        have hv1 : (ψ uGF).val = 1 := by
          generalize (ψ uGF).val = z at hne; fin_cases z
          · exact absurd rfl hne
          · rfl
        exact ⟨⟨g.val, congrArg Units.val (ψ.injective ((Units.ext hv1).trans (map_one ψ).symm))⟩,
          Units.ext rfl⟩
      exact ⟨(Subgroup.topEquiv.trans Subgroup.topEquiv).trans
        (eGL.trans (MulEquiv.ofBijective _ hbij).symm)⟩

private def swap01Three : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.swap (0 : Fin 3) 1)

private lemma swap01Three_ne_one : swap01Three ≠ 1 := fun h1 ↦ by
  have h0 := congrFun (DFunLike.congr_fun h1 (Pi.single (0 : Fin 3) 1)) 0; revert h0; decide

private lemma three_le_natCard_sl3_galoisField_two_one :
    3 ≤ Nat.card (Matrix.SpecialLinearGroup (Fin 3) (GaloisField 2 1)) := by
  let tr : ∀ (i j : Fin 3), i ≠ j → Matrix.SpecialLinearGroup (Fin 3) (GaloisField 2 1) :=
    fun i j hij ↦ ⟨1 + Matrix.single i j 1, by
      simpa only [Matrix.transvection] using
        Matrix.det_transvection_of_ne i j hij (1 : GaloisField 2 1)⟩
  let f : Fin 3 → Matrix.SpecialLinearGroup (Fin 3) (GaloisField 2 1)
    | 0 => 1 | 1 => tr 0 1 (by decide) | 2 => tr 1 0 (by decide)
  have hne01 : f 0 ≠ f 1 := fun h ↦ one_ne_zero <| by
    simpa only [f, tr, Matrix.SpecialLinearGroup.coe_one, Matrix.add_apply, Matrix.single_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), and_self, ↓reduceIte, zero_add] using
      (congrFun (congrFun (congrArg Subtype.val h) 0) 1).symm
  have hne02 : f 0 ≠ f 2 := fun h ↦ one_ne_zero <| by
    simpa only [f, tr, Matrix.SpecialLinearGroup.coe_one, Matrix.add_apply, Matrix.single_apply,
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0), and_self, ↓reduceIte, zero_add] using
      (congrFun (congrFun (congrArg Subtype.val h) 1) 0).symm
  have hne12 : f 1 ≠ f 2 := fun h ↦ one_ne_zero <| by
    simpa only [f, tr, Matrix.add_apply, Matrix.single_apply, Fin.reduceEq, and_self, ↓reduceIte,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), zero_add] using
      congrFun (congrFun (congrArg Subtype.val h) 0) 1
  have hinj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab hne01 | exact absurd hab hne02 | exact absurd hab hne12 |
        exact absurd hab.symm hne01 | exact absurd hab.symm hne02 | exact absurd hab.symm hne12
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hinj

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for dropping transitivity on
nonzero vectors in `PaperLib.LinearEquiv.hering_transitiveLinear`: the order-$2$ coordinate-swap
subgroup $G_0 = \langle \mathrm{swap}_{0,1} \rangle \le \mathrm{GL}_3(\mathbb{F}_2)$ is nontrivial,
fails to act transitively on $\mathbb{F}_2^3 \setminus \{0\}$, and does not satisfy
`LinearEquiv.IsHeringTransitiveLinear 2 3 G₀` (its order $2$ does not divide
$|\Gamma\mathrm{L}_1(\mathbb{F}_8)| = 21$, is strictly smaller than $|\mathrm{SL}_3(\mathbb{F}_2)|$,
and dimension $3$ excludes $\mathrm{Sp}_{2a}$, $G_2$, and every sporadic class). -/
theorem LinearEquiv.hering_sharpness_zpowers_swap_two_three :
    let G₀ : Subgroup ((Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2)) :=
      Subgroup.zpowers (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.swap (0 : Fin 3) 1))
    Nontrivial G₀ ∧
      ¬ (∀ u w : Fin 3 → ZMod 2, u ≠ 0 → w ≠ 0 →
          ∃ g : G₀, (g : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2)) u = w) ∧
      ¬ LinearEquiv.IsHeringTransitiveLinear 2 3 G₀ := by
  intro G₀
  have hG₀ : G₀ = Subgroup.zpowers swap01Three := rfl
  have hsq : swap01Three ^ 2 = 1 := by
    ext v i; change v (Equiv.swap (0 : Fin 3) 1 (Equiv.swap 0 1 i)) = v i; simp
  have hnt : Nontrivial G₀ :=
    ⟨⟨1, Subgroup.one_mem _⟩, ⟨swap01Three, hG₀ ▸ Subgroup.mem_zpowers swap01Three⟩,
      fun h ↦ swap01Three_ne_one (congrArg Subtype.val h).symm⟩
  have hnotTrans : ¬ (∀ u w : Fin 3 → ZMod 2, u ≠ 0 → w ≠ 0 →
      ∃ g : G₀, (g : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2)) u = w) := fun htrans ↦ by
    obtain ⟨⟨g, hg⟩, hgw⟩ := htrans (Pi.single 2 1) (Pi.single 0 1) (by decide) (by decide)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hG₀ ▸ hg)
    have hsqz : swap01Three ^ (2 : ℤ) = 1 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hsq]
    have hg_eq : g = swap01Three ^ (k % 2) := by
      rw [← hk]; conv_lhs => rw [show k = 2 * (k / 2) + k % 2 by omega]
      rw [zpow_add, zpow_mul, hsqz, one_zpow, one_mul]
    have h2 : g (Pi.single 2 1) 2 = 1 := by
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
      · rw [hg_eq, h0, zpow_zero]; decide
      · rw [hg_eq, h1, zpow_one]; decide
    have h2' : g (Pi.single 2 1) 2 = 0 := by rw [hgw]; decide
    exact absurd (h2.symm.trans h2') (by decide)
  have hnotHering : ¬ LinearEquiv.IsHeringTransitiveLinear 2 3 G₀ := by
    have : Finite ((Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2)) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have hc2 : Nat.card G₀ = 2 := by
      rw [hG₀, Nat.card_zpowers]; exact orderOf_eq_prime hsq swap01Three_ne_one
    rintro ((⟨e, he⟩ | ⟨a, f, ha, _, hd, _, N, _, ⟨eN⟩⟩ | ⟨a, f, _, _, hd, _⟩ |
        ⟨_, f, _, hd, _⟩) |
      ((⟨_, _, _⟩ | ⟨_, _, _⟩) |
        (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩)))
    · let ι : G₀ →* LinearEquiv.semilinearOne (ZMod 2) (GaloisField 2 3) :=
        { toFun := fun g ↦ ⟨(e.symm.trans g.val).trans e, he g.val g.property⟩
          map_one' := Subtype.ext <| LinearEquiv.ext fun x ↦ by simp
          map_mul' := fun x y ↦ Subtype.ext <| LinearEquiv.ext fun v ↦ by simp }
      have hinj : Function.Injective ι := fun x y hxy ↦ Subtype.ext <| LinearEquiv.ext fun v ↦ by
        have hv := DFunLike.congr_fun (congrArg Subtype.val hxy) (e v)
        simpa only [ι, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.trans_apply,
          LinearEquiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] using hv
      have hdvd := Subgroup.card_dvd_of_injective ι hinj
      rw [hc2, LinearEquiv.natCard_semilinearOne_galoisField 2 3 (by decide)] at hdvd; omega
    · have ha3 : a = 3 :=
        (Nat.prime_three.eq_one_or_self_of_dvd a ⟨f, hd⟩).resolve_left (by omega)
      subst ha3; have hf1 : f = 1 := by nlinarith
      subst hf1
      have hle : Nat.card (Matrix.SpecialLinearGroup (Fin 3) (GaloisField 2 1)) ≤ 2 :=
        calc Nat.card (Matrix.SpecialLinearGroup (Fin 3) (GaloisField 2 1))
          _ = Nat.card N := (Nat.card_congr eN.toEquiv).symm
          _ ≤ Nat.card G₀ := Subgroup.card_le_card_group N
          _ = 2 := hc2
      have h3 := three_le_natCard_sl3_galoisField_two_one; omega
    · have : 2 ∣ 3 := ⟨a * f, by linarith⟩; omega
    · omega
    all_goals omega
  exact ⟨hnt, hnotTrans, hnotHering⟩

/-- Under standard Lean axioms, base case for `PaperLib.MulAction.hering_affineTwoTransitive`:
$\mathrm{Sym}(\mathbb{Z}/3\mathbb{Z})$ acting on $\mathbb{Z}/3\mathbb{Z}$ admits a Hering
affine decomposition (`p = 3`, `d = 1`, `G₀ = ⊤`). -/
theorem MulAction.hasHeringAffineDecomposition_perm_zmod_three :
    MulAction.HasHeringAffineDecomposition (Equiv.Perm (ZMod 3)) (ZMod 3) := by
  obtain ⟨p, d, G₀, hp, hd, hcard, _, _, _, htrans, φ, e, heq, _⟩ :=
    MulAction.isAffineTwoTransitive_perm_zmod_three
  have hpd : p ^ d = 3 := by rw [← hcard, Nat.card_zmod]
  have hd1 : d = 1 := by
    by_contra hne
    have h2d : 2 ≤ d := by omega
    have h4 : 2 ^ 2 ≤ p ^ d := Nat.le_trans (Nat.pow_le_pow_right (by decide) h2d)
      (Nat.pow_le_pow_left hp.two_le d)
    omega
  subst hd1
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, 1, hp, G₀, le_rfl, hcard, htrans,
    Or.inl (LinearEquiv.isHeringInfiniteFamily_dim_one p G₀), ⟨φ, e, heq⟩⟩

-- Standard-Lean-axioms base-case witnesses (affine Hering and almost simple action branches) and
-- hypothesis-sharpness counterexample (dropping 2-transitivity to 1-transitivity) for
-- `PaperLib.MulAction.classification_doublyTransitive`.
example :
    (MulAction.HasHeringAffineDecomposition (Equiv.Perm (ZMod 3)) (ZMod 3) ∨
      MulAction.IsAlmostSimpleTwoTransitiveAction (Equiv.Perm (ZMod 3)) (ZMod 3)) ∧
    (MulAction.HasHeringAffineDecomposition (alternatingGroup (Fin 5)) (Fin 5) ∨
      MulAction.IsAlmostSimpleTwoTransitiveAction (alternatingGroup (Fin 5)) (Fin 5)) := by
  have hAS := MulAction.isAlmostSimpleTwoTransitive_alternatingGroup_fin_five
  refine ⟨Or.inl MulAction.hasHeringAffineDecomposition_perm_zmod_three,
    Or.inr ((MulAction.isAlmostSimpleTwoTransitiveAction_iff _ _).mpr
      ⟨hAS.1, hAS.2.1, hAS.2.2.1, hAS.2.2.2.1, Or.inl ⟨by simp, by
        intro _ _ σ hσ
        exact ⟨⟨σ, by convert hσ⟩, rfl⟩⟩⟩)⟩

example :
    let C₄ : Subgroup (Equiv.Perm (ZMod 4)) := Subgroup.zpowers (Equiv.addLeft (1 : ZMod 4))
    2 ≤ Nat.card (ZMod 4) ∧ MulAction.IsPretransitive C₄ (ZMod 4) ∧
      ¬ MulAction.IsMultiplyPretransitive C₄ (ZMod 4) 2 ∧
      ¬ (MulAction.HasHeringAffineDecomposition C₄ (ZMod 4) ∨
          MulAction.IsAlmostSimpleTwoTransitiveAction C₄ (ZMod 4)) := by
  intro C₄
  obtain ⟨hcard, h1, hnot2, hnotAff, hnotAS⟩ :=
    MulAction.cameronPraeger_sharpness_zpowers_addLeft_zmod_four
  exact ⟨hcard, h1, hnot2, fun h ↦ h.elim
    (fun hHering ↦ hnotAff
      (PaperLib.MulAction.HasHeringAffineDecomposition.isAffineTwoTransitive hHering))
    (fun hAct ↦ hnotAS
      (PaperLib.MulAction.isAlmostSimpleTwoTransitive_of_isAlmostSimpleTwoTransitiveAction hAct))⟩

end StandardAxiomsWitnesses

end PaperLib
