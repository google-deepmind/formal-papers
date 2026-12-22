module

public import PaperLib.GroupTheory.LatticeSubgroup.Basic
public import PaperLib.GroupTheory.LatticeSubgroup.ClassicalPronormal
public import PaperLib.GroupTheory.LatticeSubgroup.Normalizer
public import PaperLib.GroupTheory.LatticeSubgroup.Nilpotent
public import Mathlib.Data.Fintype.Order

import Mathlib.Tactic.Group

/-!
# Pronormal, Maximal, and Nilpotent $L$-Subgroups

This module develops pronormal and maximal $L$-subgroups over a complete lattice or frame $L$,
including level-cut reduction, homomorphic images, normalizers, set products with normal
$L$-subgroups, maximality, subnormality, and nilpotent rigidity:

1. **Pronormality and maximality (`LSubgroup.IsPronormalIn`, `LSubgroup.IsMaximalIn`)**: An
   $L$-subgroup `η` is pronormal in `μ` if `η ≤ μ` and for every $L$-point `a_x ≤ μ` there exists
   `b_y ≤ η ⊔ η.conjPt a x` with `η.conjPt b y = η.conjPt a x`; it is maximal in `μ` if it is
   proper in `μ` (`LSubgroup.IsProperIn`) and admits no strictly intermediate $L$-subgroup.
2. **Permanence and structural theorems (in Lean with standard axioms)**:
   - Reduction to and from classical pronormality on characteristic $L$-subgroups
     (`LSubgroup.ofSubgroup_isPronormalIn`, `LSubgroup.ofSubgroup_isPronormalIn_iff`).
   - Level-cut subgroups over an upper well-ordered frame (`LSubgroup.IsPronormalIn.levelSubgroup`),
     surjective homomorphic images under the sup-property (`LSubgroup.IsPronormalIn.map`), and
     intermediate overgroups (`LSubgroup.IsPronormalIn.mono`).
   - Normality implies pronormality (`LSubgroup.IsNormalIn.isPronormalIn`), coset normalizers of
     pronormal $L$-subgroups with matching tip are pronormal (`LSubgroup.IsPronormalIn.normalizer`),
     and set products of normal $L$-subgroups with pronormal $L$-subgroups of matching tip are
     pronormal (`LSubgroup.IsNormalIn.setProdNormal_isPronormalIn`).
   - Maximality implies pronormality over any frame (`LSubgroup.IsMaximalIn.isPronormalIn`).
   - **Subnormality theorem**: every pronormal subnormal $L$-subgroup over a frame is normal
     (`LSubgroup.IsPronormalIn.isNormalIn_of_isSubnormalIn`,
     `LSubgroup.IsPronormalIn.iff_isNormalIn_of_isSubnormalIn`).
   - **Nilpotent rigidity**: in a nilpotent $L$-group over a frame, an $L$-subgroup sharing its
     tip and tail is normal iff it is pronormal
     (`LSubgroup.IsPronormalIn.isNormalIn_iff_of_isNilpotent`).
3. **Non-abelian witnesses**:
   - In `Equiv.Perm (Fin 4)` over `Bool`, the characteristic $L$-subgroup of the $8$-element Sylow
     $2$-subgroup `closure {Equiv.swap 1 3, c[0, 1, 2, 3]}` is pronormal in `⊤` and not normal.
   - In `DihedralGroup 4` over `Bool`, the characteristic $L$-subgroup of
     `zpowers (DihedralGroup.sr 0)` is not pronormal in `⊤`.

## Main declarations

- `LSubgroup.IsPronormalIn`, `LSubgroup.isPronormalIn_def`, `LSubgroup.isPronormalIn_iff`,
  `LSubgroup.IsPronormalIn.le`, `LSubgroup.isPronormalIn_self`, `LSubgroup.IsPronormalIn.mono`.
- `LSubgroup.IsMaximalIn`, `LSubgroup.isMaximalIn_def`, `LSubgroup.isMaximalIn_iff`,
  `LSubgroup.IsMaximalIn.isProperIn`, `LSubgroup.IsMaximalIn.le`, `LSubgroup.IsMaximalIn.ne`,
  `LSubgroup.IsMaximalIn.eq_or_eq`.
- `LSubgroup.ofSubgroup_isPronormalIn`, `LSubgroup.ofSubgroup_isPronormalIn_iff`,
  `LSubgroup.IsPronormalIn.levelSubgroup`, `LSubgroup.IsPronormalIn.map`,
  `LSubgroup.IsNormalIn.isPronormalIn`, `LSubgroup.IsPronormalIn.normalizer`,
  `LSubgroup.IsNormalIn.setProdNormal_isPronormalIn`, `LSubgroup.IsMaximalIn.isPronormalIn`,
  `LSubgroup.IsPronormalIn.isNormalIn_of_isSubnormalIn`,
  `LSubgroup.IsPronormalIn.iff_isNormalIn_of_isSubnormalIn`,
  `LSubgroup.IsPronormalIn.isNormalIn_iff_of_isNilpotent`.
- `LSubgroup.permFinFour_dihedral_ofSubgroup_pronormal_not_normal`,
  `LSubgroup.dihedralFour_zpowers_sr_ofSubgroup_not_pronormal`.

## References

* Iffat Jahan, Ananya Manas, *Pronormal L-subgroups of an L-group*, arXiv:2506.21652 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LSubgroup

/-! ### 1. Pronormality and Maximality Definitions -/

section Defs

variable {G L : Type*} [Group G] [CompleteLattice L]

/-- An $L$-subgroup `η` is *pronormal in* `μ` if `η ≤ μ` and for every $L$-point `a_x ≤ μ`
there exists an $L$-point `b_y ≤ η ⊔ η.conjPt a x` such that `η.conjPt b y = η.conjPt a x`. -/
def IsPronormalIn (η μ : LSubgroup G L) : Prop :=
  η ≤ μ ∧ ∀ (a : L) (x : G), a ≤ μ x →
    ∃ (b : L) (y : G), b ≤ (η ⊔ η.conjPt a x) y ∧ η.conjPt b y = η.conjPt a x

/-- Definitional characterization of `LSubgroup.IsPronormalIn`. -/
lemma isPronormalIn_def (η μ : LSubgroup G L) :
    η.IsPronormalIn μ ↔
      η ≤ μ ∧ ∀ (a : L) (x : G), a ≤ μ x →
        ∃ (b : L) (y : G), b ≤ (η ⊔ η.conjPt a x) y ∧ η.conjPt b y = η.conjPt a x :=
  Iff.rfl

/-- Unfolding lemma for `LSubgroup.IsPronormalIn`. -/
@[simp, grind =]
lemma isPronormalIn_iff {η μ : LSubgroup G L} :
    η.IsPronormalIn μ ↔
      η ≤ μ ∧ ∀ (a : L) (x : G), a ≤ μ x →
        ∃ (b : L) (y : G), b ≤ (η ⊔ η.conjPt a x) y ∧ η.conjPt b y = η.conjPt a x :=
  Iff.rfl

/-- Underlying inclusion `η ≤ μ` of `η.IsPronormalIn μ`. -/
lemma IsPronormalIn.le {η μ : LSubgroup G L} (h : η.IsPronormalIn μ) : η ≤ μ :=
  h.1

/-- Pronormality descends to intermediate $L$-subgroups `η ≤ ν ≤ μ`. -/
theorem IsPronormalIn.mono {η ν μ : LSubgroup G L}
    (hη : η ≤ ν) (hν : ν ≤ μ) (hμ : η.IsPronormalIn μ) : η.IsPronormalIn ν :=
  ⟨hη, fun a x hax ↦ hμ.2 a x (hax.trans (hν x))⟩

/-- Every normal $L$-subgroup of `μ` is pronormal in `μ`. -/
theorem IsNormalIn.isPronormalIn {η μ : LSubgroup G L} (h : η.IsNormalIn μ) :
    η.IsPronormalIn μ := by
  refine ⟨h.1, fun a x ha ↦ ⟨a ⊓ η 1, 1, ?_, ?_⟩⟩
  · have h1 : a ⊓ η 1 = η.conjPt a x 1 := by simp
    exact h1 ▸ (le_sup_right : η.conjPt a x ≤ η ⊔ η.conjPt a x) 1
  · ext g
    rw [conjPt_apply, conjPt_apply, one_mul, inv_one, mul_one, inf_assoc,
      inf_of_le_right (η.apply_le_one g)]
    refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
    · exact (le_inf inf_le_right (inf_le_left.trans ha)).trans (h.2 g x)
    · have ha' : a ≤ μ x⁻¹ := by simpa [μ.apply_inv] using ha
      have hle : a ⊓ η (x * g * x⁻¹) ≤ η (x * g * x⁻¹) ⊓ μ x⁻¹ :=
        le_inf inf_le_right (inf_le_left.trans ha')
      have hconj := hle.trans (h.2 (x * g * x⁻¹) x⁻¹)
      have heq : x⁻¹ * (x * g * x⁻¹) * (x⁻¹)⁻¹ = g := by group
      rwa [heq] at hconj

/-- Every $L$-subgroup is pronormal in itself. -/
theorem isPronormalIn_self (μ : LSubgroup G L) : μ.IsPronormalIn μ :=
  (IsNormalIn.refl μ).isPronormalIn

/-- An $L$-subgroup `η` is *maximal in* `μ` if `η` is proper in `μ` and every $L$-subgroup `θ`
with `η ≤ θ ≤ μ` satisfies `θ = η ∨ θ = μ`. -/
def IsMaximalIn (η μ : LSubgroup G L) : Prop :=
  η.IsProperIn μ ∧ ∀ θ : LSubgroup G L, η ≤ θ → θ ≤ μ → θ = η ∨ θ = μ

/-- Definitional characterization of `LSubgroup.IsMaximalIn`. -/
lemma isMaximalIn_def (η μ : LSubgroup G L) :
    η.IsMaximalIn μ ↔
      η.IsProperIn μ ∧ ∀ θ : LSubgroup G L, η ≤ θ → θ ≤ μ → θ = η ∨ θ = μ :=
  Iff.rfl

/-- Unfolding lemma for `LSubgroup.IsMaximalIn`. -/
@[simp, grind =]
lemma isMaximalIn_iff {η μ : LSubgroup G L} :
    η.IsMaximalIn μ ↔
      η.IsProperIn μ ∧ ∀ θ : LSubgroup G L, η ≤ θ → θ ≤ μ → θ = η ∨ θ = μ :=
  Iff.rfl

/-- Underlying properness `η.IsProperIn μ` of `η.IsMaximalIn μ`. -/
lemma IsMaximalIn.isProperIn {η μ : LSubgroup G L} (h : η.IsMaximalIn μ) : η.IsProperIn μ :=
  h.1

/-- Underlying inclusion `η ≤ μ` of `η.IsMaximalIn μ`. -/
lemma IsMaximalIn.le {η μ : LSubgroup G L} (h : η.IsMaximalIn μ) : η ≤ μ :=
  h.1.1

/-- Strictness `η ≠ μ` of `η.IsMaximalIn μ`. -/
lemma IsMaximalIn.ne {η μ : LSubgroup G L} (h : η.IsMaximalIn μ) : η ≠ μ :=
  h.1.2.2

/-- Trichotomy characterization of intermediate $L$-subgroups for `η.IsMaximalIn μ`. -/
lemma IsMaximalIn.eq_or_eq {η μ : LSubgroup G L} (h : η.IsMaximalIn μ)
    {θ : LSubgroup G L} (hηθ : η ≤ θ) (hθμ : θ ≤ μ) : θ = η ∨ θ = μ :=
  h.2 θ hηθ hθμ

/-- The characteristic $L$-subgroup of `⊤ : Subgroup G` is `⊤ : LSubgroup G L`. -/
@[simp]
lemma ofSubgroup_top : ofSubgroup (L := L) (⊤ : Subgroup G) = ⊤ := by
  ext x
  simp

/-- If `H.IsPronormalIn K` as classical subgroups of `G`, then `ofSubgroup H` is pronormal in
`ofSubgroup K` over any complete lattice `L`. -/
theorem ofSubgroup_isPronormalIn {H K : Subgroup G} (hHK : H.IsPronormalIn K) :
    (ofSubgroup (L := L) H).IsPronormalIn (ofSubgroup K) := by
  refine ⟨ofSubgroup_mono hHK.1, fun a x ha ↦ ?_⟩
  classical
  by_cases hx : x ∈ K
  · obtain ⟨y', hy'Sup, hy'Eq⟩ := hHK.2 x⁻¹ (K.inv_mem hx)
    refine ⟨a, y'⁻¹, ?_, ?_⟩
    · let θ : LSubgroup G L := ofSubgroup H ⊔ (ofSubgroup H).conjPt a x
      have hθ1 : a ≤ θ 1 := by
        have htop : (⊤ : L) ≤ θ 1 :=
          (ofSubgroup_apply_of_mem (L := L) H.one_mem).symm.trans_le
            ((le_sup_left : ofSubgroup (L := L) H ≤ θ) 1)
        exact le_top.trans htop
      have hsub : H ⊔ Subgroup.conj x⁻¹ H ≤ θ.levelSubgroup a hθ1 := by
        refine sup_le ?_ ?_
        · intro h hh
          rw [mem_levelSubgroup_iff]
          exact le_top.trans
            ((ofSubgroup_apply_of_mem (L := L) hh).symm.trans_le
              ((le_sup_left : ofSubgroup (L := L) H ≤ θ) h))
        · intro g hg
          rw [Subgroup.mem_conj_iff, inv_inv] at hg
          rw [mem_levelSubgroup_iff]
          have hpt : a ≤ (ofSubgroup (L := L) H).conjPt a x g := by
            rw [conjPt_apply, ofSubgroup_apply_of_mem hg, inf_top_eq]
          exact hpt.trans ((le_sup_right : (ofSubgroup (L := L) H).conjPt a x ≤ θ) g)
      exact hsub (inv_mem hy'Sup)
    · ext g
      rw [conjPt_apply, conjPt_apply, inv_inv]
      by_cases hg : g ∈ Subgroup.conj x⁻¹ H
      · have hgx : x * g * x⁻¹ ∈ H := by simpa [Subgroup.mem_conj_iff] using hg
        have hgy : y'⁻¹ * g * y' ∈ H := by
          rw [← hy'Eq, Subgroup.mem_conj_iff] at hg
          exact hg
        rw [ofSubgroup_apply_of_mem hgy, ofSubgroup_apply_of_mem hgx]
      · have hgx : x * g * x⁻¹ ∉ H := fun h ↦ hg (by simpa [Subgroup.mem_conj_iff] using h)
        have hgy : y'⁻¹ * g * y' ∉ H := fun h ↦ by
          apply hg
          rw [← hy'Eq, Subgroup.mem_conj_iff]
          exact h
        rw [ofSubgroup_apply_of_notMem hgy, ofSubgroup_apply_of_notMem hgx]
  · rw [ofSubgroup_apply_of_notMem hx] at ha
    have habot : a = ⊥ := le_bot_iff.mp ha
    subst habot
    exact ⟨⊥, 1, bot_le, by rw [conjPt_bot, conjPt_bot]⟩

end Defs

/-! ### 2. Characteristic, Level-Cut, Image, Normalizer, and Set-Product Theorems -/

section FrameProperties

variable {G H L : Type*} [Group G] [Order.Frame L]

/-- Over a nontrivial frame, `ofSubgroup H` is pronormal in `ofSubgroup K` iff
`H.IsPronormalIn K`. -/
theorem ofSubgroup_isPronormalIn_iff [Nontrivial L] {H K : Subgroup G} (hHK : H ≤ K) :
    (ofSubgroup (L := L) H).IsPronormalIn (ofSubgroup K) ↔ H.IsPronormalIn K := by
  refine ⟨fun hprn ↦ ⟨hHK, fun x hx ↦ ?_⟩, ofSubgroup_isPronormalIn⟩
  have ha : (⊤ : L) ≤ ofSubgroup (L := L) K x⁻¹ := by
    rw [ofSubgroup_apply_of_mem (K.inv_mem hx)]
  obtain ⟨b, y', hb, heq⟩ := hprn.2 ⊤ x⁻¹ ha
  have hb_top : b = ⊤ := by
    have h1 := congrArg (fun ν : LSubgroup G L ↦ ν 1) heq
    simpa [conjPt_apply, ofSubgroup_apply_of_mem H.one_mem] using h1
  subst hb_top
  have hsup_le :
      ofSubgroup (L := L) H ⊔ (ofSubgroup H).conjPt ⊤ x⁻¹ ≤
        ofSubgroup (H ⊔ Subgroup.conj x H) := by
    refine sup_le (ofSubgroup_mono le_sup_left) ?_
    rw [ofSubgroup_conjPt, inv_inv]
    exact ofSubgroup_mono le_sup_right
  have hy'_mem : y' ∈ H ⊔ Subgroup.conj x H := by
    by_contra hnot
    have htop := hb.trans (hsup_le y')
    rw [ofSubgroup_apply_of_notMem hnot] at htop
    exact top_ne_bot (le_bot_iff.mp htop)
  refine ⟨y'⁻¹, inv_mem hy'_mem, ?_⟩
  have hconj_eq :
      ofSubgroup (L := L) (Subgroup.conj y'⁻¹ H) =
        ofSubgroup (L := L) (Subgroup.conj x H) := by
    rw [← ofSubgroup_conjPt, heq, ofSubgroup_conjPt, inv_inv]
  ext g
  constructor <;> intro hg
  · by_contra hnot
    have hval := congrArg (fun ν : LSubgroup G L ↦ ν g) hconj_eq
    rw [ofSubgroup_apply_of_mem hg, ofSubgroup_apply_of_notMem hnot] at hval
    exact top_ne_bot hval
  · by_contra hnot
    have hval := congrArg (fun ν : LSubgroup G L ↦ ν g) hconj_eq
    rw [ofSubgroup_apply_of_notMem hnot, ofSubgroup_apply_of_mem hg] at hval
    exact top_ne_bot hval.symm

private lemma hasSupProperty_of_upperWellOrdered {X : Type*}
    (hL : ∀ S : Set L, S.Nonempty → sSup S ∈ S) (ν : X → L) :
    LSubset.HasSupProperty ν := by
  intro A hA
  have hmem := hL (ν '' A) (hA.image ν)
  obtain ⟨a₀, ha₀, heq⟩ := hmem
  refine ⟨a₀, ha₀, ?_⟩
  have hsup : (⨆ a ∈ A, ν a) = sSup (ν '' A) := by
    refine le_antisymm (iSup₂_le fun a ha ↦ le_sSup ⟨a, ha, rfl⟩) ?_
    refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    exact le_iSup₂ (f := fun z (_ : z ∈ A) ↦ ν z) a ha
  exact hsup.trans heq.symm

/-- If `L` is an upper well-ordered frame and `η.IsPronormalIn μ`, then every level subgroup
`η.levelSubgroup t ht` is pronormal in `μ.levelSubgroup t _`. -/
theorem IsPronormalIn.levelSubgroup (hL : ∀ S : Set L, S.Nonempty → sSup S ∈ S)
    {η μ : LSubgroup G L} (hη : η.IsPronormalIn μ) (t : L) (ht : t ≤ η 1) :
    (η.levelSubgroup t ht).IsPronormalIn (μ.levelSubgroup t (ht.trans (hη.le 1))) := by
  refine ⟨fun x hx ↦ hx.trans (hη.le x), fun x hx ↦ ?_⟩
  have hxinv : t ≤ μ x⁻¹ := by simpa [μ.apply_inv] using hx
  obtain ⟨b, y', hb, heq⟩ := hη.2 t x⁻¹ hxinv
  have htb : t ≤ b := by
    have h1 := congrArg (fun ν : LSubgroup G L ↦ ν 1) heq
    simp only [conjPt_apply, mul_one, mul_inv_cancel] at h1
    have ht1 : t ⊓ η 1 = t := inf_of_le_left ht
    rw [ht1] at h1
    calc
      t = b ⊓ η 1 := h1.symm
      _ ≤ b := inf_le_left
  let ν : G → L := (η : G → L) ⊔ (η.conjPt t x⁻¹ : G → L)
  have hsup_ν : LSubset.HasSupProperty ν := hasSupProperty_of_upperWellOrdered hL ν
  have ht_tip : t ≤ LSubset.tip ν := by
    have h1 : ν 1 = η 1 ⊔ η.conjPt t x⁻¹ 1 := rfl
    exact (ht.trans le_sup_left).trans (h1 ▸ LSubset.le_tip ν 1)
  have hgen : LSubset.level (η ⊔ η.conjPt t x⁻¹ : LSubgroup G L) t =
      (Subgroup.closure (LSubset.level ν t) : Set G) := by
    rw [gen_sup_eq]
    exact gen_sup hsup_ν t ht_tip
  have hy'_clo : y' ∈ Subgroup.closure (LSubset.level ν t) := by
    have hmem : y' ∈ LSubset.level (η ⊔ η.conjPt t x⁻¹ : LSubgroup G L) t := htb.trans hb
    rwa [hgen] at hmem
  have hlev_sub : LSubset.level ν t ⊆
      ((η.levelSubgroup t ht ⊔ Subgroup.conj x (η.levelSubgroup t ht) : Subgroup G) : Set G) := by
    intro z hz
    rw [LSubset.mem_level_iff] at hz
    have hpair_mem := hL {η z, η.conjPt t x⁻¹ z} ⟨η z, by simp⟩
    have hpair_sup : sSup ({η z, η.conjPt t x⁻¹ z} : Set L) = η z ⊔ η.conjPt t x⁻¹ z := by
      refine le_antisymm (sSup_le fun w hw ↦ ?_) (sup_le (le_sSup (by simp)) (le_sSup (by simp)))
      rcases hw with rfl | rfl
      · exact le_sup_left
      · exact le_sup_right
    rw [hpair_sup] at hpair_mem
    rcases hpair_mem with hleft | hright
    · have htz : t ≤ η z := hz.trans hleft.le
      exact Subgroup.mem_sup_left htz
    · have htz : t ≤ η (x⁻¹ * z * x) := by
        have h1 : t ≤ η.conjPt t x⁻¹ z := hz.trans hright.le
        simpa [conjPt_apply] using h1.trans inf_le_right
      exact Subgroup.mem_sup_right (Subgroup.mem_conj_iff.mpr htz)
  have hy'_mem : y' ∈ η.levelSubgroup t ht ⊔ Subgroup.conj x (η.levelSubgroup t ht) :=
    (Subgroup.closure_le _).mpr hlev_sub hy'_clo
  refine ⟨y'⁻¹, inv_mem hy'_mem, ?_⟩
  ext g
  rw [Subgroup.mem_conj_iff, Subgroup.mem_conj_iff, inv_inv]
  simp only [mem_levelSubgroup_iff]
  have heqg := congrArg (fun θ : LSubgroup G L ↦ θ g) heq
  simp only [conjPt_apply, inv_inv] at heqg
  constructor <;> intro hg
  · have hle : t ≤ b ⊓ η (y' * g * y'⁻¹) := le_inf htb hg
    rw [heqg] at hle
    exact hle.trans inf_le_right
  · have hle : t ≤ t ⊓ η (x⁻¹ * g * x) := le_inf le_rfl hg
    rw [← heqg] at hle
    exact hle.trans inf_le_right

/-- Over a frame, homomorphic images preserve binary joins of $L$-subgroups. -/
lemma map_sup [Group H] (f : G →* H) (θ₁ θ₂ : LSubgroup G L) :
    (θ₁ ⊔ θ₂).map f = θ₁.map f ⊔ θ₂.map f :=
  le_antisymm
    (map_le_iff_le_comap.mpr
      (sup_le (map_le_iff_le_comap.mp le_sup_left) (map_le_iff_le_comap.mp le_sup_right)))
    (sup_le (map_mono le_sup_left) (map_mono le_sup_right))

/-- Over a frame, the image of a pronormal $L$-subgroup under a surjective homomorphism is
pronormal in the image whenever `μ` satisfies the sup-property. -/
theorem IsPronormalIn.map [Group H] {f : G →* H} (hf : Function.Surjective f)
    {η μ : LSubgroup G L} (hsup : LSubset.HasSupProperty (μ : G → L))
    (hη : η.IsPronormalIn μ) : (η.map f).IsPronormalIn (μ.map f) := by
  refine ⟨map_mono hη.le, fun a x' ha ↦ ?_⟩
  obtain ⟨x_wit, hx_wit⟩ := hf x'
  have hAne : (f ⁻¹' {x'}).Nonempty := ⟨x_wit, hx_wit⟩
  obtain ⟨x, hx, hsup_eq⟩ := hsup (f ⁻¹' {x'}) hAne
  have hfx : f x = x' := hx
  have hax : a ≤ μ x := by
    rw [map_apply, LSubset.map_def] at ha
    exact ha.trans hsup_eq.le
  obtain ⟨b, y, hb, heq⟩ := hη.2 a x hax
  refine ⟨b, f y, ?_, ?_⟩
  · have hmem : b ≤ ((η ⊔ η.conjPt a x).map f) (f y) := by
      rw [map_apply]
      exact hb.trans (LSubset.le_map_apply f ((η ⊔ η.conjPt a x : LSubgroup G L) : G → L) y)
    rwa [map_sup, map_conjPt, hfx] at hmem
  · rw [← map_conjPt, heq, map_conjPt, hfx]

/-- Over a frame, if `η` is pronormal in `μ` and shares the tip of `μ`, then `normalizer η μ` is
pronormal in `μ`. -/
theorem IsPronormalIn.normalizer {η μ : LSubgroup G L} (hη : η.IsPronormalIn μ)
    (htip : LSubset.tip (η : G → L) = LSubset.tip μ) :
    (LSubgroup.normalizer η μ).IsPronormalIn μ := by
  have h1 : η 1 = μ 1 := by rwa [← η.tip_eq_apply_one, ← μ.tip_eq_apply_one]
  refine ⟨normalizer_le η μ, fun a x ha ↦ ?_⟩
  obtain ⟨c, z, hc, heq⟩ := hη.2 a x ha
  have hac : a ≤ c := by
    have heq1 := congrArg (fun ν : LSubgroup G L ↦ ν 1) heq
    simp only [conjPt_apply, mul_one, mul_inv_cancel] at heq1
    have ha1 : a ≤ η 1 := ha.trans ((μ.apply_le_one x).trans h1.symm.le)
    rw [inf_of_le_left ha1] at heq1
    calc
      a = c ⊓ η 1 := heq1.symm
      _ ≤ c := inf_le_left
  have haμz : a ≤ μ z := by
    have hsupμ : η ⊔ η.conjPt a x ≤ μ := sup_le hη.le (conjPt_le_of_point_mem ha hη.le)
    exact hac.trans (hc.trans (hsupμ z))
  have haμxz : a ≤ μ (x * z⁻¹) := by
    calc
      a = a ⊓ a := (inf_idem a).symm
      _ ≤ μ x ⊓ μ z⁻¹ := inf_le_inf ha (by simpa [μ.apply_inv] using haμz)
      _ ≤ μ (x * z⁻¹) := μ.min_le_mul x z⁻¹
  have hcomm : ∀ g : G, a ⊓ η ((x * z⁻¹)⁻¹ * g * (x * z⁻¹)) = a ⊓ η g := by
    intro g
    have heqg := congrArg (fun ν : LSubgroup G L ↦ ν (x⁻¹ * g * x)) heq
    simp only [conjPt_apply] at heqg
    have hlhs : z * (x⁻¹ * g * x) * z⁻¹ = (x * z⁻¹)⁻¹ * g * (x * z⁻¹) := by group
    have hrhs : x * (x⁻¹ * g * x) * x⁻¹ = g := by group
    rw [hlhs, hrhs] at heqg
    have hmeet := congrArg (fun u : L ↦ a ⊓ u) heqg
    simpa only [← inf_assoc, inf_of_le_left hac, inf_idem] using hmeet
  have haN : a ≤ LSubgroup.normalizer η μ (x * z⁻¹) := by
    rw [normalizer_apply]
    exact le_iSup_of_le a (le_iSup_of_le ⟨haμxz, setProd_point_comm_iff.mpr hcomm⟩ le_rfl)
  let θ : LSubgroup G L := LSubgroup.normalizer η μ ⊔ (LSubgroup.normalizer η μ).conjPt a x
  have hleθ : η ⊔ η.conjPt a x ≤ θ :=
    sup_le_sup (le_normalizer hη.le) (conjPt_mono (le_normalizer hη.le) a x)
  have hax_θ : a ≤ θ x := by
    have h1θ : a ≤ θ (x * z⁻¹) := haN.trans ((le_sup_left : LSubgroup.normalizer η μ ≤ θ) _)
    have h2θ : a ≤ θ z := hac.trans (hc.trans (hleθ z))
    have hmul : (x * z⁻¹) * z = x := by group
    calc
      a = a ⊓ a := (inf_idem a).symm
      _ ≤ θ (x * z⁻¹) ⊓ θ z := inf_le_inf h1θ h2θ
      _ ≤ θ ((x * z⁻¹) * z) := θ.min_le_mul (x * z⁻¹) z
      _ = θ x := by rw [hmul]
  exact ⟨a, x, hax_θ, rfl⟩

private lemma conjPt_eq_conjPt_one_of_isNormalIn {θ μ : LSubgroup G L}
    (hθ : θ.IsNormalIn μ) {a : L} {z : G} (ha : a ≤ μ z) (g : G) :
    θ.conjPt a z g = a ⊓ θ g := by
  rw [conjPt_apply]
  refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
  · have ha' : a ≤ μ z⁻¹ := by simpa [μ.apply_inv] using ha
    have h1 := (le_inf inf_le_right (inf_le_left.trans ha')).trans (hθ.2 (z * g * z⁻¹) z⁻¹)
    have heq : z⁻¹ * (z * g * z⁻¹) * (z⁻¹)⁻¹ = g := by group
    rwa [heq] at h1
  · exact (le_inf inf_le_right (inf_le_left.trans ha)).trans (hθ.2 g z)

/-- Over a frame, if `θ.IsNormalIn μ`, `η.IsPronormalIn μ`, and `LSubset.tip θ = LSubset.tip η`,
then the set product `setProdNormal hθ hη.le` is pronormal in `μ`. -/
theorem IsNormalIn.setProdNormal_isPronormalIn {θ η μ : LSubgroup G L}
    (hθ : θ.IsNormalIn μ) (hη : η.IsPronormalIn μ)
    (htip : LSubset.tip (θ : G → L) = LSubset.tip η) :
    (setProdNormal hθ hη.le).IsPronormalIn μ := by
  have h1 : θ 1 = η 1 := by rwa [← θ.tip_eq_apply_one, ← η.tip_eq_apply_one]
  let π : LSubgroup G L := setProdNormal hθ hη.le
  have hηπ : η ≤ π := fun g ↦ by
    have hle : η g ≤ θ 1 ⊓ η g := le_inf ((η.apply_le_one g).trans h1.symm.le) le_rfl
    exact hle.trans (LSubset.le_setProd (one_mul g))
  refine ⟨setProdNormal_le hθ hη.le, fun a x ha ↦ ?_⟩
  let b : L := a ⊓ θ 1
  have hba : b ≤ a := inf_le_left
  obtain ⟨c, y, hc, heq_η⟩ := hη.2 b x (hba.trans ha)
  have hbc : b ≤ c := by
    have heq1 := congrArg (fun ν : LSubgroup G L ↦ ν 1) heq_η
    simp only [conjPt_apply, mul_one, mul_inv_cancel] at heq1
    have hb1 : b ≤ η 1 := (inf_le_right : b ≤ θ 1).trans h1.le
    rw [inf_of_le_left hb1] at heq1
    calc
      b = c ⊓ η 1 := heq1.symm
      _ ≤ c := inf_le_left
  have hbμy : b ≤ μ y := by
    have hsupμ : η ⊔ η.conjPt b x ≤ μ :=
      sup_le hη.le (conjPt_le_of_point_mem (hba.trans ha) hη.le)
    exact hbc.trans (hc.trans (hsupμ y))
  have hθ_conj : θ.conjPt b y = θ.conjPt a x := by
    ext g
    rw [conjPt_eq_conjPt_one_of_isNormalIn hθ hbμy g,
      conjPt_eq_conjPt_one_of_isNormalIn hθ ha g]
    dsimp only [b]
    rw [inf_assoc, inf_of_le_right (θ.apply_le_one g)]
  have hη_conj : η.conjPt b y = η.conjPt a x := by
    ext g
    have heqg := congrArg (fun ν : LSubgroup G L ↦ ν g) heq_η
    simp only [conjPt_apply] at heqg ⊢
    calc
      b ⊓ η (y * g * y⁻¹)
        = (a ⊓ η 1) ⊓ η (y * g * y⁻¹) := by dsimp only [b]; rw [h1]
      _ = ((c ⊓ η 1) ⊓ η (y * g * y⁻¹)) := by
          have hb_eq : a ⊓ η 1 = c ⊓ η 1 := by
            have heq1 := congrArg (fun ν : LSubgroup G L ↦ ν 1) heq_η
            simpa [conjPt_apply, b, h1] using heq1.symm
          rw [hb_eq]
      _ = c ⊓ (η 1 ⊓ η (y * g * y⁻¹)) := inf_assoc c (η 1) _
      _ = c ⊓ η (y * g * y⁻¹) := by rw [inf_of_le_right (η.apply_le_one _)]
      _ = b ⊓ η (x * g * x⁻¹) := heqg
      _ = (a ⊓ η 1) ⊓ η (x * g * x⁻¹) := by dsimp only [b]; rw [h1]
      _ = a ⊓ (η 1 ⊓ η (x * g * x⁻¹)) := inf_assoc a (η 1) _
      _ = a ⊓ η (x * g * x⁻¹) := by rw [inf_of_le_right (η.apply_le_one _)]
  refine ⟨b, y, ?_, ?_⟩
  · have hsupπ : η ⊔ η.conjPt b x ≤ π ⊔ π.conjPt a x :=
      sup_le_sup hηπ (conjPt_le_conjPt hηπ hba x)
    exact hbc.trans (hc.trans (hsupπ y))
  · ext g
    have hL := congrArg (fun ν : LSubgroup G L ↦ ν g) (conjPt_setProdNormal hθ hη.le b y)
    have hR := congrArg (fun ν : LSubgroup G L ↦ ν g) (conjPt_setProdNormal hθ hη.le a x)
    simp only [setProdOfComm_apply] at hL hR
    rw [hL, hR, hθ_conj, hη_conj]

end FrameProperties

/-! ### 3. Maximality, Subnormality, and Nilpotency -/

section MaximalitySubnormalNilpotent

variable {G L : Type*} [Group G] [Order.Frame L]

private def frameHimp (p q : L) : L :=
  sSup {c : L | c ⊓ p ≤ q}

private lemma frameHimp_inf_le (p q : L) : frameHimp p q ⊓ p ≤ q := by
  rw [frameHimp, inf_comm, inf_sSup_eq]
  refine iSup₂_le fun c hc ↦ ?_
  rw [inf_comm]
  exact hc

private lemma le_frameHimp_iff {r p q : L} : r ≤ frameHimp p q ↔ r ⊓ p ≤ q :=
  ⟨fun h ↦ (inf_le_inf_right p h).trans (frameHimp_inf_le p q), fun h ↦ le_sSup h⟩

/-- Every maximal $L$-subgroup of `μ` over a frame is pronormal in `μ`. -/
theorem IsMaximalIn.isPronormalIn {η μ : LSubgroup G L} (hmax : η.IsMaximalIn μ) :
    η.IsPronormalIn μ := by
  have hnorm_or : normalizer η μ = η ∨ normalizer η μ = μ :=
    hmax.eq_or_eq (le_normalizer hmax.le) (normalizer_le η μ)
  rcases hnorm_or with hN | hN
  · refine ⟨hmax.le, fun a x ha ↦ ?_⟩
    by_cases hconj : η.conjPt a x ≤ η
    · let σfun : G → L := fun g ↦ frameHimp a (η (x⁻¹ * g * x)) ⊓ μ g
      have hσ_isLSub : IsLSubgroup σfun := by
        rw [isLSubgroup_iff_le_inv]
        refine ⟨fun g h ↦ le_inf ?_ ?_, fun g ↦ le_inf ?_ ?_⟩
        · rw [le_frameHimp_iff]
          have h1 : (σfun g ⊓ σfun h) ⊓ a ≤ (σfun g ⊓ a) ⊓ (σfun h ⊓ a) :=
            le_inf (inf_le_inf_right a inf_le_left) (inf_le_inf_right a inf_le_right)
          have h2 : σfun g ⊓ a ≤ η (x⁻¹ * g * x) :=
            (inf_le_inf_right a inf_le_left).trans (frameHimp_inf_le a (η (x⁻¹ * g * x)))
          have h3 : σfun h ⊓ a ≤ η (x⁻¹ * h * x) :=
            (inf_le_inf_right a inf_le_left).trans (frameHimp_inf_le a (η (x⁻¹ * h * x)))
          have hmul : (x⁻¹ * g * x) * (x⁻¹ * h * x) = x⁻¹ * (g * h) * x := by group
          exact h1.trans ((inf_le_inf h2 h3).trans (hmul ▸ η.min_le_mul _ _))
        · exact (inf_le_inf inf_le_right inf_le_right).trans (μ.min_le_mul g h)
        · rw [le_frameHimp_iff]
          have h1 : σfun g ⊓ a ≤ η (x⁻¹ * g * x) :=
            (inf_le_inf_right a inf_le_left).trans (frameHimp_inf_le a (η (x⁻¹ * g * x)))
          have heq : (x⁻¹ * g * x)⁻¹ = x⁻¹ * g⁻¹ * x := by group
          rwa [← η.apply_inv (x⁻¹ * g * x), heq] at h1
        · exact inf_le_right.trans (μ.apply_inv g).ge
      let σ : LSubgroup G L := ofIsLSubgroup hσ_isLSub
      have hησ : η ≤ σ := by
        intro g
        refine le_inf (le_frameHimp_iff.mpr ?_) (hmax.le g)
        have hg := hconj (x⁻¹ * g * x)
        have heq : x * (x⁻¹ * g * x) * x⁻¹ = g := by group
        rw [conjPt_apply, heq, inf_comm] at hg
        exact hg
      have hσμ : σ ≤ μ := fun g ↦ inf_le_right
      rcases hmax.eq_or_eq hησ hσμ with hση | hσμ_eq
      · have hconj_inv : η.conjPt a x⁻¹ ≤ η := by
          intro g
          have hle1 : η.conjPt a x⁻¹ g ≤ frameHimp a (η (x⁻¹ * g * x)) := by
            rw [le_frameHimp_iff, conjPt_apply, inv_inv]
            exact inf_le_left.trans inf_le_right
          have hle2 : η.conjPt a x⁻¹ g ≤ μ g := by
            rw [conjPt_apply, inv_inv]
            have ha' : a ≤ μ x⁻¹ := by simpa [μ.apply_inv] using ha
            have h1 : a ⊓ η (x⁻¹ * g * x) ≤ (μ x ⊓ μ (x⁻¹ * g * x)) ⊓ μ x⁻¹ :=
              le_inf (le_inf (inf_le_left.trans ha) (inf_le_right.trans (hmax.le _)))
                (inf_le_left.trans ha')
            have heq : x * (x⁻¹ * g * x) * x⁻¹ = g := by group
            calc
              a ⊓ η (x⁻¹ * g * x)
                ≤ (μ x ⊓ μ (x⁻¹ * g * x)) ⊓ μ x⁻¹ := h1
              _ ≤ μ (x * (x⁻¹ * g * x)) ⊓ μ x⁻¹ := inf_le_inf_right _ (μ.min_le_mul _ _)
              _ ≤ μ (x * (x⁻¹ * g * x) * x⁻¹) := μ.min_le_mul _ _
              _ = μ g := by rw [heq]
          have hleσ : η.conjPt a x⁻¹ g ≤ σ g := le_inf hle1 hle2
          rwa [hση] at hleσ
        have haN : a ≤ normalizer η μ x := by
          rw [normalizer_eq_iSup_conjPt_symm]
          exact le_iSup_of_le a (le_iSup_of_le ⟨ha, hconj, hconj_inv⟩ le_rfl)
        rw [hN] at haN
        exact ⟨a, x, haN.trans ((le_sup_left : η ≤ η ⊔ η.conjPt a x) x), rfl⟩
      · have hxμ : μ x ≤ σ x := hσμ_eq.ge x
        have ha_himp : a ≤ frameHimp a (η (x⁻¹ * x * x)) :=
          ha.trans (hxμ.trans inf_le_left)
        have hax : a ≤ η x := by
          have heq : x⁻¹ * x * x = x := by group
          rw [heq, le_frameHimp_iff, inf_idem] at ha_himp
          exact ha_himp
        exact ⟨a, x, hax.trans ((le_sup_left : η ≤ η ⊔ η.conjPt a x) x), rfl⟩
    · have hθ_le : η ⊔ η.conjPt a x ≤ μ := sup_le hmax.le (conjPt_le_of_point_mem ha hmax.le)
      have hθ_ne : η ⊔ η.conjPt a x ≠ η :=
        fun heq ↦ hconj ((le_sup_right : η.conjPt a x ≤ η ⊔ η.conjPt a x).trans heq.le)
      have hθ_eq : η ⊔ η.conjPt a x = μ :=
        (hmax.eq_or_eq le_sup_left hθ_le).resolve_left hθ_ne
      exact ⟨a, x, hθ_eq.symm ▸ ha, rfl⟩
  · exact ((isNormalIn_iff_normalizer_eq hmax.le).mpr hN).isPronormalIn

private lemma isNormalIn_of_step_two {η θ ν : LSubgroup G L}
    (h1 : η.IsNormalIn θ) (h2 : θ.IsNormalIn ν) (hp : η.IsPronormalIn ν) :
    η.IsNormalIn ν := by
  rw [isNormalIn_iff_forall_conjPt_le]
  refine ⟨h1.1.trans h2.1, fun a g ha ↦ ?_⟩
  have hconjθ : η.conjPt a g ≤ θ := by
    intro x
    have ha' : a ≤ ν g⁻¹ := by simpa [ν.apply_inv] using ha
    have hle : a ⊓ η (g * x * g⁻¹) ≤ θ (g * x * g⁻¹) ⊓ ν g⁻¹ :=
      le_inf (inf_le_right.trans (h1.1 _)) (inf_le_left.trans ha')
    have hnorm := hle.trans (h2.2 (g * x * g⁻¹) g⁻¹)
    have heq : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x := by group
    rwa [heq] at hnorm
  obtain ⟨b, y, hb, heq⟩ := hp.2 a g ha
  have hby : b ≤ θ y := hb.trans ((sup_le h1.1 hconjθ) y)
  rw [← heq]
  exact conjPt_of_isNormalIn h1 hby

private lemma isNormalIn_of_normalClosureSeries_eq :
    ∀ (m : ℕ) (η μ : LSubgroup G L),
      η.IsPronormalIn μ → normalClosureSeries η μ m = η → η.IsNormalIn μ
  | 0, η, μ, _, hm => by
    have hμ : μ = η := hm
    exact hμ ▸ IsNormalIn.refl η
  | 1, η, μ, hp, hm => by
    have hcl : normalClosure η μ = η := hm
    exact hcl ▸ isNormalIn_normalClosure hp.le
  | m + 2, η, μ, hp, hm => by
    let θ₁ := normalClosureSeries η μ (m + 1)
    let θ₀ := normalClosureSeries η μ m
    have hηθ₁ : η ≤ θ₁ := le_normalClosureSeries hp.le (m + 1)
    have hθ₁θ₀ : θ₁ ≤ θ₀ := normalClosureSeries_succ_le hp.le m
    have hθ₀μ : θ₀ ≤ μ := normalClosureSeries_antitone hp.le (Nat.zero_le m)
    have hN1 : η.IsNormalIn θ₁ := by
      have hprev := normalClosureSeries_isNormalIn_prev hp.le (m + 1)
      change (normalClosureSeries η μ (m + 2)).IsNormalIn θ₁ at hprev
      rwa [hm] at hprev
    have hN2 : θ₁.IsNormalIn θ₀ := normalClosureSeries_isNormalIn_prev hp.le m
    have hp' : η.IsPronormalIn θ₀ := hp.mono (hηθ₁.trans hθ₁θ₀) hθ₀μ
    have hN0 : η.IsNormalIn θ₀ := isNormalIn_of_step_two hN1 hN2 hp'
    have hθ₁_eq : θ₁ = η := normalClosure_eq_self_of_isNormalIn hN0
    exact isNormalIn_of_normalClosureSeries_eq (m + 1) η μ hp hθ₁_eq

/-- Every pronormal subnormal $L$-subgroup over a frame is normal. -/
theorem IsPronormalIn.isNormalIn_of_isSubnormalIn {η μ : LSubgroup G L}
    (hp : η.IsPronormalIn μ) (hs : η.IsSubnormalIn μ) : η.IsNormalIn μ := by
  obtain ⟨_, m, hm⟩ := hs
  exact isNormalIn_of_normalClosureSeries_eq m η μ hp hm

/-- Over a frame, a subnormal $L$-subgroup of `μ` is pronormal in `μ` iff it is normal in `μ`. -/
theorem IsPronormalIn.iff_isNormalIn_of_isSubnormalIn {η μ : LSubgroup G L}
    (hs : η.IsSubnormalIn μ) : η.IsPronormalIn μ ↔ η.IsNormalIn μ :=
  ⟨fun hp ↦ hp.isNormalIn_of_isSubnormalIn hs, fun hn ↦ hn.isPronormalIn⟩

/-- In a nilpotent $L$-group `μ` over a frame, an $L$-subgroup `η ≤ μ` having the same tip and
tail as `μ` is normal in `μ` iff it is pronormal in `μ`. -/
theorem IsPronormalIn.isNormalIn_iff_of_isNilpotent {η μ : LSubgroup G L}
    (hμ : μ.IsNilpotent) (hημ : η ≤ μ)
    (htip : LSubset.tip (η : G → L) = LSubset.tip μ)
    (htail : LSubset.tail (η : G → L) = LSubset.tail μ) :
    η.IsNormalIn μ ↔ η.IsPronormalIn μ :=
  (IsPronormalIn.iff_isNormalIn_of_isSubnormalIn
    (IsSubnormalIn.of_isNilpotent hμ hημ htip htail)).symm

end MaximalitySubnormalNilpotent

/-! ### 4. Concrete Non-Abelian Positive and Negative Witnesses -/

section Witnesses

open Equiv Equiv.Perm

/-- In `Equiv.Perm (Fin 4)` over `Bool`, the characteristic $L$-subgroup of the $8$-element
Sylow $2$-subgroup `closure {Equiv.swap 1 3, c[0, 1, 2, 3]}` is pronormal in `⊤` and not normal.
-/
theorem permFinFour_dihedral_ofSubgroup_pronormal_not_normal :
    let D : Subgroup (Perm (Fin 4)) := Subgroup.closure {Equiv.swap 1 3, c[0, 1, 2, 3]}
    let η : LSubgroup (Perm (Fin 4)) Bool := ofSubgroup D
    η.IsPronormalIn ⊤ ∧ ¬ η.IsNormalIn ⊤ := by
  intro D η
  obtain ⟨_, _, hD_prn, hD_not_norm⟩ := Subgroup.permFinFour_dihedral_witness
  refine ⟨?_, ?_⟩
  · rw [← ofSubgroup_top]
    exact ofSubgroup_isPronormalIn (Subgroup.isPronormalIn_top_iff.mpr hD_prn)
  · intro hN
    apply hD_not_norm
    refine ⟨fun d hd g ↦ ?_⟩
    have hle := hN.2 d g
    rw [top_apply, ofSubgroup_apply_of_mem hd, inf_top_eq] at hle
    by_contra hnot
    rw [ofSubgroup_apply_of_notMem hnot] at hle
    exact top_ne_bot (le_bot_iff.mp hle)

/-- In `DihedralGroup 4` over `Bool`, the characteristic $L$-subgroup of
`Subgroup.zpowers (DihedralGroup.sr 0)` is not pronormal in `⊤`. -/
theorem dihedralFour_zpowers_sr_ofSubgroup_not_pronormal :
    let K : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.sr 0)
    let η : LSubgroup (DihedralGroup 4) Bool := ofSubgroup K
    ¬ η.IsPronormalIn ⊤ := by
  intro K η hprn
  rw [← ofSubgroup_top, ofSubgroup_isPronormalIn_iff (le_top : K ≤ ⊤),
    Subgroup.isPronormalIn_top_iff] at hprn
  exact Subgroup.not_isPronormal_zpowers_sr_dihedralFour hprn

end Witnesses

end LSubgroup
