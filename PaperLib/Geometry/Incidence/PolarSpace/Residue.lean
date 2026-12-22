module

public import PaperLib.Geometry.Incidence.PolarSpace.ProjectiveRank
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Point–Line Residues, Biduality $K^{\perp\perp} = K$, and Finite Polar Space Orders

This module develops the residue polar space $\mathrm{Res}(K)$ at any singular subspace $K$ of a
projective polar space $(P, L)$ of rank $n$:
- `PolarSpace.ResiduePoint K` and `PolarSpace.ResidueLine K` with `[Membership]` given by
  subspace containment `X.val ≤ Z.val`.
- Mutual-induction proof of biduality `PolarSpace.SingularSubspace.setPerp_setPerp_eq`
  ($K^{\perp\perp} = K$) and `PolarSpace.isPolarSpace_residue` for `K.rank + 2 ≤ n`.
- The order isomorphism `PolarSpace.residueSubspaceOrderIso` identifying singular subspaces of
  $\mathrm{Res}(K)$ with `[K, ·)` in `SingularSubspace P L`, Grassmannian Veblen–Young
  verification, and `PolarSpace.isProjectivePolarSpace_residue` of rank `n - K.rank`.
- Finite polar spaces `PolarSpace.IsFinitePolarSpace P L n s t` with parameters `2 ≤ s`, `1 ≤ t`,
  line size `s + 1`, and `t + 1` maximal singular subspaces through each rank-`(n - 1)` subspace,
  together with `PolarSpace.isFinitePolarSpace_residue`.
- Hyperbolic lines `PolarSpace.hyperbolicLine` and `PolarSpace.HasHyperbolicOrder`.

## Main declarations

- `PolarSpace.ResiduePoint`, `PolarSpace.ResidueLine`, `PolarSpace.instMembershipResidue`:
  points (singular subspaces covering `K`) and lines (rank-`(K.rank + 2)` singular subspaces
  containing `K`) of the residue $\mathrm{Res}(K)$.
- `PolarSpace.SingularSubspace.setPerp_setPerp_eq`: double orthogonal complement
  $K^{\perp\perp} = K$ for every singular subspace `K`.
- `PolarSpace.isPolarSpace_residue`, `PolarSpace.residueSubspaceOrderIso`,
  `PolarSpace.isProjectivePolarSpace_residue`: Buekenhout–Shult and projective polar space
  structure of rank `n - K.rank` on $\mathrm{Res}(K)$.
- `PolarSpace.IsFinitePolarSpace`, `PolarSpace.isFinitePolarSpace_residue`: finite polar spaces
  of order `(s, ..., s, t)` and preservation under passing to residues.
- `PolarSpace.hyperbolicLine`, `PolarSpace.two_le_natCard_hyperbolicLine`,
  `PolarSpace.HasHyperbolicOrder`: hyperbolic lines $\{x, y\}^{\perp\perp}$ and hyperbolic order.

## References

* Antonio Pasini, *Computations regarding certain graphs associated to finite polar spaces*,
  arXiv:2105.12616 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PolarSpace

open Configuration

section ResidueTypes

/-- Points of the residue $\mathrm{Res}(K)$: singular subspaces `X` covering `K` (`K ⋖ X`). -/
structure ResiduePoint {P L : Type*} [Membership P L] (K : SingularSubspace P L) where
  /-- Underlying singular subspace containing and covering `K`. -/
  val : SingularSubspace P L
  /-- Covering property `K ⋖ val`. -/
  covBy : K ⋖ val

/-- Lines of the residue $\mathrm{Res}(K)$: singular subspaces `Z` containing `K` of rank
`K.rank + 2`. -/
structure ResidueLine {P L : Type*} [Membership P L] (K : SingularSubspace P L) where
  /-- Underlying singular subspace containing `K`. -/
  val : SingularSubspace P L
  /-- Containment `K ≤ val`. -/
  le : K ≤ val
  /-- Rank `val.rank = K.rank + 2`. -/
  rank_eq : val.rank = K.rank + 2

namespace ResiduePoint

/-- `ResiduePoint.val` is injective. -/
theorem val_injective {P L : Type*} [Membership P L] {K : SingularSubspace P L} :
    Function.Injective (ResiduePoint.val (K := K))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Two residue points are equal iff their underlying singular subspaces coincide. -/
@[ext] theorem ext {P L : Type*} [Membership P L] {K : SingularSubspace P L}
    {X Y : ResiduePoint K} (h : X.val = Y.val) : X = Y :=
  val_injective h

/-- Two residue points are equal iff their underlying singular subspaces coincide. -/
@[simp] theorem val_inj {P L : Type*} [Membership P L] {K : SingularSubspace P L}
    {X Y : ResiduePoint K} : X.val = Y.val ↔ X = Y :=
  val_injective.eq_iff

/-- Every point of $\mathrm{Res}(K)$ contains `K`. -/
theorem le {P L : Type*} [Membership P L] {K : SingularSubspace P L} (X : ResiduePoint K) :
    K ≤ X.val :=
  X.covBy.le

/-- Every point of $\mathrm{Res}(K)$ strictly contains `K`. -/
theorem lt {P L : Type*} [Membership P L] {K : SingularSubspace P L} (X : ResiduePoint K) :
    K < X.val :=
  X.covBy.lt

/-- Every point of $\mathrm{Res}(K)$ has rank `K.rank + 1`. -/
@[simp, grind =] theorem rank_val {P L : Type*} [Membership P L] {K : SingularSubspace P L}
    {n : ℕ} [IsProjectivePolarSpace P L n] (X : ResiduePoint K) :
    X.val.rank = K.rank + 1 :=
  (SingularSubspace.rank_succ_of_covBy X.covBy).symm

end ResiduePoint

namespace ResidueLine

/-- `ResidueLine.val` is injective. -/
theorem val_injective {P L : Type*} [Membership P L] {K : SingularSubspace P L} :
    Function.Injective (ResidueLine.val (K := K))
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- Two residue lines are equal iff their underlying singular subspaces coincide. -/
@[ext] theorem ext {P L : Type*} [Membership P L] {K : SingularSubspace P L}
    {Z₁ Z₂ : ResidueLine K} (h : Z₁.val = Z₂.val) : Z₁ = Z₂ :=
  val_injective h

/-- Two residue lines are equal iff their underlying singular subspaces coincide. -/
@[simp] theorem val_inj {P L : Type*} [Membership P L] {K : SingularSubspace P L}
    {Z₁ Z₂ : ResidueLine K} : Z₁.val = Z₂.val ↔ Z₁ = Z₂ :=
  val_injective.eq_iff

end ResidueLine

/-- Incidence of `ResiduePoint K` and `ResidueLine K`: subspace containment `X.val ≤ Z.val`. -/
instance instMembershipResidue {P L : Type*} [Membership P L] (K : SingularSubspace P L) :
    Membership (ResiduePoint K) (ResidueLine K) where
  mem Z X := X.val ≤ Z.val

/-- Unfolding of incidence in the residue $\mathrm{Res}(K)$. -/
@[simp, grind =] theorem mem_residueLine_iff {P L : Type*} [Membership P L]
    {K : SingularSubspace P L} {X : ResiduePoint K} {Z : ResidueLine K} :
    X ∈ Z ↔ X.val ≤ Z.val := Iff.rfl

end ResidueTypes

section ResiduePolarSpace

open SingularSubspace

variable {P L : Type*} [Membership P L] {n : ℕ} [hPPS : IsProjectivePolarSpace P L n]

private def joinPoint (X : SingularSubspace P L) (p : P)
    (hp : ∀ x ∈ X, Collinear L x p) : SingularSubspace P L :=
  supOfIsPerp (fun _ hx _ hy ↦ (mem_pointSubspace_iff (L := L)).mp hy ▸ hp _ hx)

private lemma joinPoint_eq_of_covBy {K X : SingularSubspace P L} (hKX : K ⋖ X) {p : P}
    (hpX : p ∈ X) (hpK : p ∉ K) :
    joinPoint K p (fun _ hx ↦ X.collinear (hKX.le hx) hpX) = X :=
  supOfIsPerp_pointSubspace_eq_of_covBy hKX hpX hpK

private lemma exists_mem_diff {A B : SingularSubspace P L} (h : A < B) : ∃ p ∈ B, p ∉ A := by
  by_contra hnone
  push Not at hnone
  exact h.not_ge hnone

include hPPS in
private lemma residue_partialLinear (K : SingularSubspace P L) :
    PartialLinear (ResiduePoint K) (ResidueLine K) where
  eq_or_eq {X Y Z₁ Z₂} hXZ₁ hYZ₁ hXZ₂ hYZ₂ := by
    by_cases hXY : X = Y
    · exact Or.inl hXY
    · refine Or.inr ?_
      have hperp : X.val.IsPerp Y.val := fun x hx y hy ↦ Z₁.val.collinear (hXZ₁ hx) (hYZ₁ hy)
      let W := supOfIsPerp hperp
      have hX_le_W : X.val ≤ W := le_supOfIsPerp_left hperp
      have hY_le_W : Y.val ≤ W := le_supOfIsPerp_right hperp
      have hW_ne_X : W ≠ X.val := by
        intro hWX
        have hYX : Y.val ≤ X.val := hWX ▸ hY_le_W
        exact hXY (ResiduePoint.ext (eq_of_le_of_rank_eq hYX (by rw [Y.rank_val, X.rank_val])).symm)
      have hXW : X.val < W := lt_of_le_of_ne hX_le_W hW_ne_X.symm
      have hWZ₁ : W ≤ Z₁.val := supOfIsPerp_le hperp hXZ₁ hYZ₁
      have hWZ₂ : W ≤ Z₂.val := supOfIsPerp_le hperp hXZ₂ hYZ₂
      have hXZ₁_cov : X.val ⋖ Z₁.val := covBy_iff_le_and_rank_succ.mpr
        ⟨hXZ₁, by rw [X.rank_val, Z₁.rank_eq]⟩
      have hXZ₂_cov : X.val ⋖ Z₂.val := covBy_iff_le_and_rank_succ.mpr
        ⟨hXZ₂, by rw [X.rank_val, Z₂.rank_eq]⟩
      have h1 : W = Z₁.val := by
        by_contra hne
        exact hXZ₁_cov.2 hXW (lt_of_le_of_ne hWZ₁ hne)
      have h2 : W = Z₂.val := by
        by_contra hne
        exact hXZ₂_cov.2 hXW (lt_of_le_of_ne hWZ₂ hne)
      exact ResidueLine.ext (h1.symm.trans h2)

include hPPS in
private lemma residue_nonempty_points (K : SingularSubspace P L) (hKn : K.rank + 1 ≤ n) :
    Nonempty (ResiduePoint K) := by
  obtain ⟨M, hKM, hMmax⟩ := exists_le_isMax K
  have hMrk : M.rank = n := isMax_iff_rank_eq.mp hMmax
  have hlt : K < M := lt_of_le_of_ne hKM fun h ↦ by
    have hr := congrArg SingularSubspace.rank h
    omega
  obtain ⟨⟨X, hKX, _⟩, -⟩ := exists_covBy_of_lt hlt
  exact ⟨⟨X, hKX⟩⟩

include hPPS in
private lemma residue_three_le_pointsOn (K : SingularSubspace P L) (Z : ResidueLine K) :
    ∃ p₁ p₂ p₃ : ResiduePoint K,
      p₁ ∈ Z ∧ p₂ ∈ Z ∧ p₃ ∈ Z ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  have hKZ_lt : K < Z.val := lt_of_le_of_ne Z.le fun h ↦ by
    have hr := congrArg SingularSubspace.rank h
    have hz := Z.rank_eq
    omega
  obtain ⟨⟨X₁, hKX₁, hX₁Z⟩, -⟩ := exists_covBy_of_lt hKZ_lt
  have hX₁Z_lt : X₁ < Z.val := lt_of_le_of_ne hX₁Z fun h ↦ by
    have hr := congrArg SingularSubspace.rank h
    have h1 := rank_succ_of_covBy hKX₁
    have hz := Z.rank_eq
    omega
  obtain ⟨x₁, hx₁X₁, hx₁K⟩ := exists_mem_diff hKX₁.lt
  obtain ⟨y, hyZ, hyX₁⟩ := exists_mem_diff hX₁Z_lt
  have hx₁Z : x₁ ∈ Z.val := hX₁Z hx₁X₁
  have hyK : y ∉ K := fun h ↦ hyX₁ (hKX₁.le h)
  have hKy_perp : ∀ k ∈ K, Collinear L k y := fun k hk ↦ Z.val.collinear (Z.le hk) hyZ
  let X₂ : SingularSubspace P L := joinPoint K y hKy_perp
  have hKX₂ : K ⋖ X₂ := covBy_supOfIsPerp_pointSubspace hyK _
  have hX₂Z : X₂ ≤ Z.val := supOfIsPerp_le _ Z.le (pointSubspace_le_iff.mpr hyZ)
  have hx₁y : x₁ ≠ y := fun h ↦ hyX₁ (h ▸ hx₁X₁)
  let l : L := IsPolarSpace.lineThrough hx₁y (Z.val.collinear hx₁Z hyZ)
  have hx₁l : x₁ ∈ l := IsPolarSpace.mem_left_lineThrough hx₁y _
  have hyl : y ∈ l := IsPolarSpace.mem_right_lineThrough hx₁y _
  obtain ⟨x₃, hx₃l, hx₃x₁, hx₃y⟩ := IsPolarSpace.exists_ne_two_points_on (P := P) l x₁ y
  have hx₃Z : x₃ ∈ Z.val := Z.val.mem_of_line hx₁y hx₁Z hyZ hx₁l hyl hx₃l
  have hX₁_eq : joinPoint K x₁ (fun k hk ↦ Z.val.collinear (Z.le hk) hx₁Z) = X₁ :=
    joinPoint_eq_of_covBy hKX₁ hx₁X₁ hx₁K
  have hx₃K : x₃ ∉ K := by
    intro hx₃K
    have hx₃X₂ : x₃ ∈ X₂ := le_supOfIsPerp_left _ hx₃K
    have hyX₂ : y ∈ X₂ := le_supOfIsPerp_right _ rfl
    have hx₁X₂ : x₁ ∈ X₂ := X₂.mem_of_line hx₃y hx₃X₂ hyX₂ hx₃l hyl hx₁l
    have h12 : X₁ ≤ X₂ := by
      rw [← hX₁_eq]
      exact supOfIsPerp_le _ (le_supOfIsPerp_left _) (pointSubspace_le_iff.mpr hx₁X₂)
    have h1 : X₁.rank = K.rank + 1 := (rank_succ_of_covBy hKX₁).symm
    have h2 : X₂.rank = K.rank + 1 := (rank_succ_of_covBy hKX₂).symm
    have heq : X₁ = X₂ := eq_of_le_of_rank_eq h12 (by omega)
    exact hyX₁ (heq ▸ hyX₂)
  have hKx₃_perp : ∀ k ∈ K, Collinear L k x₃ := fun k hk ↦ Z.val.collinear (Z.le hk) hx₃Z
  let X₃ : SingularSubspace P L := joinPoint K x₃ hKx₃_perp
  have hKX₃ : K ⋖ X₃ := covBy_supOfIsPerp_pointSubspace hx₃K _
  have hX₃Z : X₃ ≤ Z.val := supOfIsPerp_le _ Z.le (pointSubspace_le_iff.mpr hx₃Z)
  refine ⟨⟨X₁, hKX₁⟩, ⟨X₂, hKX₂⟩, ⟨X₃, hKX₃⟩, hX₁Z, hX₂Z, hX₃Z, ?_, ?_, ?_⟩
  · intro h
    have hval : X₁ = X₂ := congrArg ResiduePoint.val h
    have hyX₂ : y ∈ X₂ := le_supOfIsPerp_right _ rfl
    exact hyX₁ (hval ▸ hyX₂)
  · intro h
    have hval : X₁ = X₃ := congrArg ResiduePoint.val h
    have hx₃X₃ : x₃ ∈ X₃ := le_supOfIsPerp_right _ rfl
    have hx₃X₁ : x₃ ∈ X₁ := hval ▸ hx₃X₃
    have hyX₁' : y ∈ X₁ := X₁.mem_of_line hx₃x₁.symm hx₁X₁ hx₃X₁ hx₁l hx₃l hyl
    exact hyX₁ hyX₁'
  · intro h
    have hval : X₂ = X₃ := congrArg ResiduePoint.val h
    have hx₃X₃ : x₃ ∈ X₃ := le_supOfIsPerp_right _ rfl
    have hx₃X₂ : x₃ ∈ X₂ := hval ▸ hx₃X₃
    have hyX₂ : y ∈ X₂ := le_supOfIsPerp_right _ rfl
    have hx₁X₂ : x₁ ∈ X₂ := X₂.mem_of_line hx₃y hx₃X₂ hyX₂ hx₃l hyl hx₁l
    have h12 : X₁ ≤ X₂ := by
      rw [← hX₁_eq]
      exact supOfIsPerp_le _ (le_supOfIsPerp_left _) (pointSubspace_le_iff.mpr hx₁X₂)
    have h1 : X₁.rank = K.rank + 1 := (rank_succ_of_covBy hKX₁).symm
    have h2 : X₂.rank = K.rank + 1 := (rank_succ_of_covBy hKX₂).symm
    have heq : X₁ = X₂ := eq_of_le_of_rank_eq h12 (by omega)
    exact hyX₁ (heq ▸ hyX₂)

include hPPS in
private lemma residue_one_le_linesThrough (K : SingularSubspace P L) (hKn : K.rank + 2 ≤ n)
    (X : ResiduePoint K) : ∃ Z : ResidueLine K, X ∈ Z := by
  obtain ⟨M, hXM, hMmax⟩ := exists_le_isMax X.val
  have hMrk : M.rank = n := isMax_iff_rank_eq.mp hMmax
  have hXrk : X.val.rank = K.rank + 1 := X.rank_val
  have hlt : X.val < M := lt_of_le_of_ne hXM fun h ↦ by
    have hr := congrArg SingularSubspace.rank h
    omega
  obtain ⟨⟨Z, hXZ, _⟩, -⟩ := exists_covBy_of_lt hlt
  have hZr : Z.rank = K.rank + 2 := by
    have := rank_succ_of_covBy hXZ
    omega
  exact ⟨⟨Z, X.le.trans hXZ.le, hZr⟩, hXZ.le⟩

include hPPS in
private lemma residue_collinear_or_existsUnique (K : SingularSubspace P L)
    (X : ResiduePoint K) (Z : ResidueLine K) :
    (∀ Y : ResiduePoint K, Y ∈ Z →
      Collinear (ResidueLine K) X Y) ∨
      ∃! W : ResiduePoint K, W ∈ Z ∧ Collinear (ResidueLine K) X W := by
  have := residue_partialLinear K
  by_cases hXZ : X ∈ Z
  · refine Or.inl fun Y hYZ ↦ ?_
    by_cases hXY : X = Y
    · subst hXY
      obtain ⟨Z', hXZ'⟩ : ∃ Z' : ResidueLine K, X ∈ Z' := ⟨Z, hXZ⟩
      exact ⟨Z', hXZ', hXZ'⟩
    · exact ⟨Z, hXZ, hYZ⟩
  · have hXZ_not : ¬ X.val ≤ Z.val := hXZ
    obtain ⟨p, hpX, hpK⟩ := exists_mem_diff X.lt
    have hpZ : p ∉ Z.val := fun hpZ ↦ hXZ_not (by
      rw [← joinPoint_eq_of_covBy X.covBy hpX hpK]
      exact supOfIsPerp_le _ Z.le (pointSubspace_le_iff.mpr hpZ))
    have hX_eq : joinPoint K p (fun k hk ↦ X.val.collinear (X.le hk) hpX) = X.val :=
      joinPoint_eq_of_covBy X.covBy hpX hpK
    by_cases hall : ∀ z ∈ Z.val, Collinear L z p
    · refine Or.inl fun Y hYZ ↦ ?_
      have hYX_perp : Y.val.IsPerp X.val := by
        have hZX_perp : Z.val.IsPerp X.val := by
          intro z hz x hx
          rw [← hX_eq] at hx
          rcases (mem_supOfIsPerp_pointSubspace_iff _).mp hx with hxK | rfl |
              ⟨k, hkK, hkp, l, hkl, hpl, hxl⟩
          · exact Z.val.collinear hz (Z.le hxK)
          · exact hall z hz
          · exact IsPolarSpace.mem_of_collinear_two hkp hkl hpl
              (Z.val.collinear hz (Z.le hkK)) (hall z hz) x hxl
        exact fun y hy x hx ↦ hZX_perp y (hYZ hy) x hx
      let S := supOfIsPerp hYX_perp
      have hXY_ne : Y ≠ X := fun h ↦ hXZ (h ▸ hYZ)
      have hinf_eq : Y.val ⊓ X.val = K := by
        have hle_inf : K ≤ Y.val ⊓ X.val := le_inf Y.le X.le
        have hlt_Y : Y.val ⊓ X.val < Y.val := lt_of_le_of_ne inf_le_left fun h ↦
          hXY_ne (ResiduePoint.ext (eq_of_le_of_rank_eq (h ▸ inf_le_right)
            (by rw [Y.rank_val, X.rank_val])))
        by_contra hne
        exact Y.covBy.2 (lt_of_le_of_ne hle_inf (Ne.symm hne)) hlt_Y
      have hSrk : S.rank = K.rank + 2 := by
        have hgr := rank_supOfIsPerp_add_rank_inf_eq hYX_perp
        change S.rank + (Y.val ⊓ X.val).rank = Y.val.rank + X.val.rank at hgr
        rw [hinf_eq, Y.rank_val, X.rank_val] at hgr
        omega
      let Z' : ResidueLine K := ⟨S, Y.le.trans (le_supOfIsPerp_left hYX_perp), hSrk⟩
      exact ⟨Z', le_supOfIsPerp_right hYX_perp, le_supOfIsPerp_left hYX_perp⟩
    · refine Or.inr ?_
      let Wval := Z.val.infSetPerp (pointSubspace L p)
      have hWZ : Wval ⋖ Z.val := covBy_infSetPerp_pointSubspace hall
      have hKW : K ≤ Wval := fun k hk ↦ mem_infSetPerp_iff.mpr
        ⟨Z.le hk, fun _ hu ↦ (mem_pointSubspace_iff (L := L)).mp hu ▸
          X.val.collinear hpX (X.le hk)⟩
      have hWrk : Wval.rank = K.rank + 1 := by
        have h1 := rank_succ_of_covBy hWZ
        have h2 := Z.rank_eq
        omega
      have hKW_cov : K ⋖ Wval := covBy_iff_le_and_rank_succ.mpr ⟨hKW, hWrk.symm⟩
      let W : ResiduePoint K := ⟨Wval, hKW_cov⟩
      have hWX_perp : Wval.IsPerp X.val := by
        intro w hw x hx
        rw [← hX_eq] at hx
        have hwp : Collinear L w p := ((mem_infSetPerp_iff.mp hw).2 p rfl).symm
        have hwZ : w ∈ Z.val := (mem_infSetPerp_iff.mp hw).1
        rcases (mem_supOfIsPerp_pointSubspace_iff _).mp hx with hxK | rfl |
            ⟨k, hkK, hkp, l, hkl, hpl, hxl⟩
        · exact Z.val.collinear hwZ (Z.le hxK)
        · exact hwp
        · exact IsPolarSpace.mem_of_collinear_two hkp hkl hpl
            (Z.val.collinear hwZ (Z.le hkK)) hwp x hxl
      let S := supOfIsPerp hWX_perp
      have hWX_ne : W ≠ X := fun h ↦ hXZ (h ▸ hWZ.le)
      have hinf_eq : Wval ⊓ X.val = K := by
        have hlt_W : Wval ⊓ X.val < Wval := lt_of_le_of_ne inf_le_left fun h ↦
          hWX_ne (ResiduePoint.ext (eq_of_le_of_rank_eq
            (show Wval ≤ X.val by rw [← h]; exact inf_le_right)
            (by rw [W.rank_val, X.rank_val])))
        by_contra hne
        exact hKW_cov.2 (lt_of_le_of_ne (le_inf hKW X.le) (Ne.symm hne)) hlt_W
      have hSrk : S.rank = K.rank + 2 := by
        have hgr := rank_supOfIsPerp_add_rank_inf_eq hWX_perp
        change S.rank + (Wval ⊓ X.val).rank = Wval.rank + X.val.rank at hgr
        rw [hinf_eq, W.rank_val, X.rank_val] at hgr
        omega
      refine ⟨W, ⟨hWZ.le, ⟨⟨S, hKW.trans (le_supOfIsPerp_left hWX_perp), hSrk⟩,
          le_supOfIsPerp_right hWX_perp, le_supOfIsPerp_left hWX_perp⟩⟩, ?_⟩
      rintro W' ⟨hW'Z, M, hXM, hW'M⟩
      have hW'X_perp : W'.val.IsPerp X.val := fun w hw x hx ↦ M.val.collinear (hW'M hw) (hXM hx)
      have hW'W : W'.val ≤ Wval := fun w hw ↦
        mem_infSetPerp_iff.mpr ⟨hW'Z hw, fun _ hu ↦
          (mem_pointSubspace_iff (L := L)).mp hu ▸ (hW'X_perp w hw p hpX).symm⟩
      exact ResiduePoint.ext (eq_of_le_of_rank_eq hW'W (by rw [W'.rank_val, W.rank_val]))

include hPPS in
private lemma residue_isPolarSpace_of_bidual (K : SingularSubspace P L) (hKn : K.rank + 2 ≤ n)
    (hbid : setPerp L (setPerp L (K : Set P)) = (K : Set P)) :
    IsPolarSpace (ResiduePoint K) (ResidueLine K) where
  toPartialLinear := residue_partialLinear K
  nonempty_points := residue_nonempty_points K (by omega)
  three_le_pointsOn := residue_three_le_pointsOn K
  one_le_linesThrough := residue_one_le_linesThrough K hKn
  collinear_or_existsUnique := residue_collinear_or_existsUnique K
  not_collinear_univ X := by
    obtain ⟨p, hpX, hpK⟩ := exists_mem_diff X.lt
    have hp_not_bid : p ∉ setPerp L (setPerp L (K : Set P)) := by rwa [hbid]
    rw [mem_setPerp_iff] at hp_not_bid
    push Not at hp_not_bid
    obtain ⟨q, hq_perp, hnpq⟩ := hp_not_bid
    have hqK : q ∉ K := fun hqK ↦ hnpq (X.val.collinear (X.le hqK) hpX)
    have hKq_perp : ∀ k ∈ K, Collinear L k q := fun k hk ↦ hq_perp k hk
    have hKq_isPerp : K.IsPerp (pointSubspace L q) :=
      fun _ hk _ hu ↦ (mem_pointSubspace_iff (L := L)).mp hu ▸ hKq_perp _ hk
    let Yval := joinPoint K q hKq_perp
    have hKY : K ⋖ Yval := covBy_supOfIsPerp_pointSubspace hqK hKq_isPerp
    refine ⟨⟨Yval, hKY⟩, fun ⟨Z, hXZ, hYZ⟩ ↦ hnpq ?_⟩
    exact Z.val.collinear (hYZ (le_supOfIsPerp_right hKq_isPerp rfl)) (hXZ hpX)

end ResiduePolarSpace

section BidualityAndResidue

open SingularSubspace

/-- **Biduality** in finite-rank projective polar spaces: `setPerp L (setPerp L K) = K` for every
singular subspace `K`. -/
theorem SingularSubspace.setPerp_setPerp_eq {P L : Type*} [Membership P L] {n : ℕ}
    [hPPS : IsProjectivePolarSpace P L n] (K : SingularSubspace P L) :
    setPerp L (setPerp L (K : Set P)) = (K : Set P) := by
  suffices h : ∀ r : ℕ, ∀ K : SingularSubspace P L, K.rank = r →
      setPerp L (setPerp L (K : Set P)) = (K : Set P) from h K.rank K rfl
  intro r
  induction r with
  | zero =>
    intro K hK
    have hKbot : K = ⊥ := by
      by_contra hne
      have := rank_pos_iff_ne_bot.mpr hne
      omega
    subst hKbot
    ext z
    simp only [mem_setPerp_iff, coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hz
    obtain ⟨w, hnw⟩ := hPPS.not_collinear_univ z
    exact hnw (hz w fun _ h ↦ h.elim).symm
  | succ r ih =>
    intro K hK
    refine Set.Subset.antisymm ?_ (fun x hx y hy ↦ (hy x hx).symm)
    intro z hz
    by_contra hzK
    have hz_perp : z ∈ setPerp L (K : Set P) := fun k hk ↦
      hz k fun k' hk' ↦ K.collinear hk' hk
    have hK_lt_n : K.rank < n := by
      rcases lt_or_eq_of_le (rank_le K) with hlt | heq
      · exact hlt
      · have hmax : IsMax K := isMax_iff_rank_eq.mpr heq
        rw [setPerp_max_eq hmax] at hz_perp
        exact absurd hz_perp hzK
    have hbot_lt : ⊥ < K := bot_lt_iff_ne_bot.mpr (rank_pos_iff_ne_bot.mp (by omega))
    obtain ⟨-, ⟨H, _, hHK_cov⟩⟩ := exists_covBy_of_lt hbot_lt
    have hHK_le : H ≤ K := hHK_cov.le
    have hHr : H.rank = r := by
      have := rank_succ_of_covBy hHK_cov
      omega
    have hH_bid := ih H hHr
    have : IsPolarSpace (ResiduePoint H) (ResidueLine H) :=
      residue_isPolarSpace_of_bidual H (by omega) hH_bid
    let Khat : ResiduePoint H := ⟨K, hHK_cov⟩
    have hzH : z ∉ H := fun hzH ↦ hzK (hHK_le hzH)
    have hHz_perp : ∀ h ∈ H, Collinear L h z := fun h hh ↦ hz_perp h (hHK_le hh)
    have hHz_isPerp : H.IsPerp (pointSubspace L z) :=
      fun _ hh _ hu ↦ (mem_pointSubspace_iff (L := L)).mp hu ▸ hHz_perp _ hh
    let Zval := joinPoint H z hHz_perp
    let Zhat : ResiduePoint H := ⟨Zval, covBy_supOfIsPerp_pointSubspace hzH hHz_isPerp⟩
    have hperp_sub : perp (ResidueLine H) Khat ⊆ perp (ResidueLine H) Zhat := by
      intro Yhat hY
      rw [mem_perp_iff] at hY ⊢
      rcases eq_or_ne Khat Yhat with rfl | hKY_ne
      · have hKZ_ne : Khat ≠ Zhat := fun h ↦ by
          have hval : K = Zval := congrArg ResiduePoint.val h
          exact hzK (hval ▸ le_supOfIsPerp_right hHz_isPerp rfl)
        obtain ⟨W, hKW, hYW⟩ := hY
        have hXZ_perp : Khat.val.IsPerp Zhat.val := by
          intro k hk w hw
          rcases (mem_supOfIsPerp_pointSubspace_iff hHz_isPerp).mp hw with hwH | rfl |
              ⟨h, hhH, hhz, l, hhl, hzl, hwl⟩
          · exact Khat.val.collinear hk (Khat.le hwH)
          · exact hz_perp k hk
          · exact IsPolarSpace.mem_of_collinear_two hhz hhl hzl
              (Khat.val.collinear hk (Khat.le hhH)) (hz_perp k hk) w hwl
        let S := supOfIsPerp hXZ_perp
        have hinf : Khat.val ⊓ Zhat.val = H := by
          have hlt : Khat.val ⊓ Zhat.val < Khat.val := lt_of_le_of_ne inf_le_left fun h ↦
            hKZ_ne (ResiduePoint.ext (eq_of_le_of_rank_eq (h ▸ inf_le_right)
              (by rw [Khat.rank_val, Zhat.rank_val])))
          by_contra hne
          exact hHK_cov.2 (lt_of_le_of_ne (le_inf Khat.le Zhat.le) (Ne.symm hne)) hlt
        have hSrk : S.rank = H.rank + 2 := by
          have hgr := rank_supOfIsPerp_add_rank_inf_eq hXZ_perp
          change S.rank + (Khat.val ⊓ Zhat.val).rank = Khat.val.rank + Zhat.val.rank at hgr
          rw [hinf, Khat.rank_val, Zhat.rank_val] at hgr
          omega
        exact ⟨⟨S, Khat.le.trans (le_supOfIsPerp_left hXZ_perp), hSrk⟩,
          le_supOfIsPerp_right hXZ_perp, le_supOfIsPerp_left hXZ_perp⟩
      · by_cases hYZ_eq : Yhat = Zhat
        · rw [hYZ_eq]
          exact IsPolarSpace.collinear_refl Zhat
        · obtain ⟨W, hKW, hYW⟩ := hY
          obtain ⟨y, hyY, hyH⟩ := exists_mem_diff Yhat.lt
          have hy_perp_K : y ∈ setPerp L (K : Set P) :=
            fun k hk ↦ W.val.collinear (hKW hk) (hYW hyY)
          have hzy : Collinear L z y := (hz y hy_perp_K).symm
          have hHy_isPerp : H.IsPerp (pointSubspace L y) :=
            fun h hh _ hu ↦ (mem_pointSubspace_iff (L := L)).mp hu ▸
              Yhat.val.collinear (Yhat.le hh) hyY
          have hY_eq : supOfIsPerp hHy_isPerp = Yhat.val :=
            supOfIsPerp_pointSubspace_eq_of_covBy Yhat.covBy hyY hyH
          have hYZ_perp : Yhat.val.IsPerp Zhat.val := by
            intro u hu w hw
            have hu' : u ∈ supOfIsPerp hHy_isPerp := by rwa [hY_eq]
            have hzu : Collinear L z u := by
              rcases (mem_supOfIsPerp_pointSubspace_iff hHy_isPerp).mp hu' with huH | rfl |
                  ⟨h, hhH, hhy, l, hhl, hyl, hul⟩
              · exact (hz_perp u (hHK_le huH)).symm
              · exact hzy
              · exact IsPolarSpace.mem_of_collinear_two hhy hhl hyl
                  (hz_perp h (hHK_le hhH)).symm hzy u hul
            rcases (mem_supOfIsPerp_pointSubspace_iff hHz_isPerp).mp hw with hwH | rfl |
                ⟨h, hhH, hhz, l, hhl, hzl, hwl⟩
            · exact Yhat.val.collinear hu (Yhat.le hwH)
            · exact hzu.symm
            · exact IsPolarSpace.mem_of_collinear_two hhz hhl hzl
                (Yhat.val.collinear hu (Yhat.le hhH)) hzu.symm w hwl
          let S := supOfIsPerp hYZ_perp
          have hinf : Yhat.val ⊓ Zhat.val = H := by
            have hlt : Yhat.val ⊓ Zhat.val < Yhat.val := lt_of_le_of_ne inf_le_left fun h ↦
              hYZ_eq (ResiduePoint.ext (eq_of_le_of_rank_eq (h ▸ inf_le_right)
                (by rw [Yhat.rank_val, Zhat.rank_val])))
            by_contra hne
            exact Yhat.covBy.2 (lt_of_le_of_ne (le_inf Yhat.le Zhat.le) (Ne.symm hne)) hlt
          have hSrk : S.rank = H.rank + 2 := by
            have hgr := rank_supOfIsPerp_add_rank_inf_eq hYZ_perp
            change S.rank + (Yhat.val ⊓ Zhat.val).rank = Yhat.val.rank + Zhat.val.rank at hgr
            rw [hinf, Yhat.rank_val, Zhat.rank_val] at hgr
            omega
          exact ⟨⟨S, Yhat.le.trans (le_supOfIsPerp_left hYZ_perp), hSrk⟩,
            le_supOfIsPerp_right hYZ_perp, le_supOfIsPerp_left hYZ_perp⟩
    have heq := IsPolarSpace.perp_subset_perp_iff.mp hperp_sub
    have hval : K = Zval := congrArg ResiduePoint.val heq
    exact hzK (hval ▸ le_supOfIsPerp_right hHz_isPerp rfl)

/-- For every singular subspace `K` with `K.rank + 2 ≤ n`, the residue
`(ResiduePoint K, ResidueLine K)` is a Buekenhout–Shult polar space. -/
theorem isPolarSpace_residue {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] (K : SingularSubspace P L) (hKn : K.rank + 2 ≤ n) :
    IsPolarSpace (ResiduePoint K) (ResidueLine K) :=
  residue_isPolarSpace_of_bidual K hKn (SingularSubspace.setPerp_setPerp_eq K)

end BidualityAndResidue

section ResidueProjective

open SingularSubspace

variable {P L : Type*} [Membership P L] {n : ℕ} [hPPS : IsProjectivePolarSpace P L n]

private lemma residue_perp_of_collinear {K : SingularSubspace P L}
    {X Y : ResiduePoint K} (hcol : Collinear (ResidueLine K) X Y) : X.val.IsPerp Y.val := by
  obtain ⟨Z, hXZ, hYZ⟩ := hcol
  exact fun x hx y hy ↦ Z.val.collinear (hXZ hx) (hYZ hy)

private lemma residue_collinear_sup {K : SingularSubspace P L} (hKn : K.rank + 2 ≤ n)
    {X Y : ResiduePoint K} (hperp : X.val.IsPerp Y.val) :
    Collinear (ResidueLine K) X Y := by
  have := isPolarSpace_residue K hKn
  by_cases hXY : X = Y
  · subst hXY
    exact IsPolarSpace.collinear_refl X
  · let S := supOfIsPerp hperp
    have hinf : X.val ⊓ Y.val = K := by
      have hlt : X.val ⊓ Y.val < X.val := lt_of_le_of_ne inf_le_left fun h ↦
        hXY (ResiduePoint.ext (eq_of_le_of_rank_eq (h ▸ inf_le_right)
          (by rw [X.rank_val, Y.rank_val])))
      by_contra hne
      exact X.covBy.2 (lt_of_le_of_ne (le_inf X.le Y.le) (Ne.symm hne)) hlt
    have hSrk : S.rank = K.rank + 2 := by
      have hgr := rank_supOfIsPerp_add_rank_inf_eq hperp
      change S.rank + (X.val ⊓ Y.val).rank = X.val.rank + Y.val.rank at hgr
      rw [hinf, X.rank_val, Y.rank_val] at hgr
      omega
    exact ⟨⟨S, X.le.trans (le_supOfIsPerp_left hperp), hSrk⟩,
      le_supOfIsPerp_left hperp, le_supOfIsPerp_right hperp⟩

include hPPS in
/-- In `Res(K)`, any singular subspace lifts to a singular subspace of `(P, L)` containing `K`. -/
private def residueToAmbient (K : SingularSubspace P L) (hKn : K.rank + 2 ≤ n)
    (U : SingularSubspace (ResiduePoint K) (ResidueLine K)) :
    { Y : SingularSubspace P L // K ≤ Y } :=
  have := isPolarSpace_residue K hKn
  ⟨⟨⟨{p : P | p ∈ K ∨ ∃ X ∈ U, p ∈ X.val}, by
      rintro p q l hpq hp hq hpl hql r hr
      rcases hp with hpK | ⟨X₁, hX₁U, hpX₁⟩
      · rcases hq with hqK | ⟨X₂, hX₂U, hqX₂⟩
        · exact Or.inl (K.mem_of_line hpq hpK hqK hpl hql hr)
        · exact Or.inr ⟨X₂, hX₂U, X₂.val.mem_of_line hpq (X₂.le hpK) hqX₂ hpl hql hr⟩
      · rcases hq with hqK | ⟨X₂, hX₂U, hqX₂⟩
        · exact Or.inr ⟨X₁, hX₁U, X₁.val.mem_of_line hpq hpX₁ (X₁.le hqK) hpl hql hr⟩
        · by_cases hX₁₂ : X₁ = X₂
          · subst hX₁₂
            exact Or.inr ⟨X₁, hX₁U, X₁.val.mem_of_line hpq hpX₁ hqX₂ hpl hql hr⟩
          · by_cases hpK : p ∈ K
            · exact Or.inr ⟨X₂, hX₂U, X₂.val.mem_of_line hpq (X₂.le hpK) hqX₂ hpl hql hr⟩
            · by_cases hqK : q ∈ K
              · exact Or.inr ⟨X₁, hX₁U, X₁.val.mem_of_line hpq hpX₁ (X₁.le hqK) hpl hql hr⟩
              · obtain ⟨Z, hX₁Z, hX₂Z⟩ := U.collinear hX₁U hX₂U
                have hrlZ : r ∈ Z.val := Z.val.mem_of_line hpq (hX₁Z hpX₁) (hX₂Z hqX₂) hpl hql hr
                by_cases hrK : r ∈ K
                · exact Or.inl hrK
                · have hKr_perp : ∀ k ∈ K, Collinear L k r :=
                    fun k hk ↦ Z.val.collinear (Z.le hk) hrlZ
                  have hKr_isPerp : K.IsPerp (pointSubspace L r) :=
                    fun k hk _ hu ↦ (mem_pointSubspace_iff (L := L)).mp hu ▸ hKr_perp k hk
                  let X₃ : ResiduePoint K :=
                    ⟨joinPoint K r hKr_perp, covBy_supOfIsPerp_pointSubspace hrK hKr_isPerp⟩
                  have hX₃Z : X₃ ∈ Z := supOfIsPerp_le hKr_isPerp
                    Z.le (pointSubspace_le_iff.mpr hrlZ)
                  have hX₃U : X₃ ∈ U := U.mem_of_line hX₁₂ hX₁U hX₂U hX₁Z hX₂Z hX₃Z
                  exact Or.inr ⟨X₃, hX₃U, le_supOfIsPerp_right hKr_isPerp rfl⟩⟩, by
      rintro x y hx hy
      rcases hx with hxK | ⟨X₁, hX₁U, hxX₁⟩
      · rcases hy with hyK | ⟨X₂, hX₂U, hyX₂⟩
        · exact K.collinear hxK hyK
        · exact X₂.val.collinear (X₂.le hxK) hyX₂
      · rcases hy with hyK | ⟨X₂, hX₂U, hyX₂⟩
        · exact X₁.val.collinear hxX₁ (X₁.le hyK)
        · obtain ⟨Z, hX₁Z, hX₂Z⟩ := U.collinear hX₁U hX₂U
          exact Z.val.collinear (hX₁Z hxX₁) (hX₂Z hyX₂)⟩, fun _ hk ↦ Or.inl hk⟩

include hPPS in
/-- Order isomorphism between singular subspaces of $\mathrm{Res}(K)$ and `{Y // K ≤ Y}` in
`(P, L)`. -/
noncomputable def residueSubspaceOrderIso (K : SingularSubspace P L) (hKn : K.rank + 2 ≤ n) :
    have := isPolarSpace_residue K hKn
    SingularSubspace (ResiduePoint K) (ResidueLine K) ≃o { Y : SingularSubspace P L // K ≤ Y } :=
  have := isPolarSpace_residue K hKn
  { toFun := residueToAmbient K hKn
    invFun := fun Y ↦
      ⟨⟨{X : ResiduePoint K | X.val ≤ Y.val}, by
          intro X₁ X₂ Z hX₁₂ hX₁Y hX₂Y hX₁Z hX₂Z X₃ hX₃Z
          have hZ_eq : supOfIsPerp (residue_perp_of_collinear ⟨Z, hX₁Z, hX₂Z⟩) = Z.val := by
            have hle := supOfIsPerp_le (residue_perp_of_collinear ⟨Z, hX₁Z, hX₂Z⟩) hX₁Z hX₂Z
            have hne : supOfIsPerp (residue_perp_of_collinear ⟨Z, hX₁Z, hX₂Z⟩) ≠ X₁.val := by
              intro heq
              have h21 : X₂.val ≤ X₁.val := heq ▸ le_supOfIsPerp_right _
              exact hX₁₂ (ResiduePoint.ext (eq_of_le_of_rank_eq h21
                (by rw [X₂.rank_val, X₁.rank_val])).symm)
            have hcov : X₁.val ⋖ Z.val :=
              covBy_iff_le_and_rank_succ.mpr ⟨hX₁Z, by rw [X₁.rank_val, Z.rank_eq]⟩
            by_contra hneZ
            exact hcov.2 (lt_of_le_of_ne (le_supOfIsPerp_left _) hne.symm)
              (lt_of_le_of_ne hle hneZ)
          have hZY : Z.val ≤ Y.val := by
            rw [← hZ_eq]
            exact supOfIsPerp_le _ hX₁Y hX₂Y
          exact hX₃Z.trans hZY⟩, by
            intro X₁ X₂ hX₁ hX₂
            have h1 : X₁.val ≤ Y.val := hX₁
            have h2 : X₂.val ≤ Y.val := hX₂
            have hperp : X₁.val.IsPerp X₂.val :=
              fun x hx y hy ↦ Y.val.collinear (h1 hx) (h2 hy)
            exact residue_collinear_sup hKn hperp⟩
    left_inv := fun U ↦ by
      ext X
      change X.val ≤ (residueToAmbient K hKn U).val ↔ X ∈ U
      refine ⟨fun hXU ↦ ?_, fun hXU x hx ↦ Or.inr ⟨X, hXU, hx⟩⟩
      obtain ⟨p, hpX, hpK⟩ := exists_mem_diff X.lt
      rcases hXU hpX with hpK' | ⟨W, hWU, hpW⟩
      · exact absurd hpK' hpK
      · have hX_eq : joinPoint K p (fun k hk ↦ X.val.collinear (X.le hk) hpX) = X.val :=
          joinPoint_eq_of_covBy X.covBy hpX hpK
        have hW_eq : joinPoint K p (fun k hk ↦ W.val.collinear (W.le hk) hpW) = W.val :=
          joinPoint_eq_of_covBy W.covBy hpW hpK
        have hXW : X = W := ResiduePoint.ext (hX_eq.symm.trans hW_eq)
        exact hXW ▸ hWU
    right_inv := fun Y ↦ by
      ext p
      change (p ∈ K ∨ ∃ X : ResiduePoint K, X.val ≤ Y.val ∧ p ∈ X.val) ↔ p ∈ Y.val
      refine ⟨?_, fun hpY ↦ ?_⟩
      · rintro (hpK | ⟨X, hXY, hpX⟩)
        · exact Y.prop hpK
        · exact hXY hpX
      · by_cases hpK : p ∈ K
        · exact Or.inl hpK
        · have hKp_perp : ∀ k ∈ K, Collinear L k p := fun k hk ↦ Y.val.collinear (Y.prop hk) hpY
          have hKp_isPerp : K.IsPerp (pointSubspace L p) :=
            fun k hk _ hu ↦ (mem_pointSubspace_iff (L := L)).mp hu ▸ hKp_perp k hk
          let X : ResiduePoint K :=
            ⟨joinPoint K p hKp_perp, covBy_supOfIsPerp_pointSubspace hpK hKp_isPerp⟩
          have hXY : X.val ≤ Y.val :=
            supOfIsPerp_le hKp_isPerp Y.prop (pointSubspace_le_iff.mpr hpY)
          exact Or.inr ⟨X, hXY, le_supOfIsPerp_right hKp_isPerp rfl⟩
    map_rel_iff' := by
      intro U₁ U₂
      change (residueToAmbient K hKn U₁).val ≤ (residueToAmbient K hKn U₂).val ↔ U₁ ≤ U₂
      refine ⟨fun h X hXU₁ ↦ ?_, fun h p hp ↦ ?_⟩
      · obtain ⟨p, hpX, hpK⟩ := exists_mem_diff X.lt
        rcases h (Or.inr ⟨X, hXU₁, hpX⟩) with hpK' | ⟨W, hWU₂, hpW⟩
        · exact absurd hpK' hpK
        · have hX_eq : joinPoint K p (fun k hk ↦ X.val.collinear (X.le hk) hpX) = X.val :=
            joinPoint_eq_of_covBy X.covBy hpX hpK
          have hW_eq : joinPoint K p (fun k hk ↦ W.val.collinear (W.le hk) hpW) = W.val :=
            joinPoint_eq_of_covBy W.covBy hpW hpK
          exact ResiduePoint.ext (hX_eq.symm.trans hW_eq) ▸ hWU₂
      · rcases hp with hpK | ⟨X, hXU₁, hpX⟩
        · exact Or.inl hpK
        · exact Or.inr ⟨X, h hXU₁, hpX⟩ }

include hPPS in
private lemma residue_hasSingularVeblenYoung (K : SingularSubspace P L) (hKn : K.rank + 2 ≤ n) :
    have := isPolarSpace_residue K hKn
    HasSingularVeblenYoung (ResiduePoint K) (ResidueLine K) := by
  have := isPolarSpace_residue K hKn
  refine ⟨fun {a b c d p lab lcd} hac had hbc hbd hab hcd _ hpb
      halab hblab hplab hclcd hdlcd hplcd ↦ ?_⟩
  by_cases hbd_eq : b = d
  · subst hbd_eq
    have heq_l : lab = lcd := PartialLinear.eq_of_ne_point hpb.symm hblab hplab hdlcd hplcd
    subst heq_l
    exact ⟨a, lab, lab, halab, hclcd, hblab, hblab, halab, halab⟩
  have ha_perp_c : a.val.IsPerp c.val := residue_perp_of_collinear hac
  have ha_perp_d : a.val.IsPerp d.val := residue_perp_of_collinear had
  have hb_perp_c : b.val.IsPerp c.val := residue_perp_of_collinear hbc
  have hb_perp_d : b.val.IsPerp d.val := residue_perp_of_collinear hbd
  have hc_perp_d : c.val.IsPerp d.val := fun x hx y hy ↦ lcd.val.collinear (hclcd hx) (hdlcd hy)
  have mk_line : ∀ {u v : ResiduePoint K} (huv : u ≠ v) (hp : u.val.IsPerp v.val),
      ∃ Z : ResidueLine K, Z.val = supOfIsPerp hp ∧ u ∈ Z ∧ v ∈ Z := by
    intro u v huv hp
    have hinf : u.val ⊓ v.val = K := by
      have hlt : u.val ⊓ v.val < u.val := lt_of_le_of_ne inf_le_left fun h ↦
        huv (ResiduePoint.ext (eq_of_le_of_rank_eq (h ▸ inf_le_right)
          (by rw [u.rank_val, v.rank_val])))
      by_contra hne
      exact u.covBy.2 (lt_of_le_of_ne (le_inf u.le v.le) (Ne.symm hne)) hlt
    have hrk : (supOfIsPerp hp).rank = K.rank + 2 := by
      have hgr := rank_supOfIsPerp_add_rank_inf_eq hp
      rw [hinf, u.rank_val, v.rank_val] at hgr
      omega
    exact ⟨⟨supOfIsPerp hp, u.le.trans (le_supOfIsPerp_left hp), hrk⟩, rfl,
      le_supOfIsPerp_left hp, le_supOfIsPerp_right hp⟩
  have hac_ne : a ≠ c := by assumption
  obtain ⟨lac, hlac_eq, halac, hclac⟩ := mk_line hac_ne ha_perp_c
  obtain ⟨lbd, hlbd_eq, hblbd, hdlbd⟩ := mk_line hbd_eq hb_perp_d
  have hsup_eq_line : ∀ {u v : ResiduePoint K} {Z : ResidueLine K} (huv : u ≠ v)
      (huZ : u ∈ Z) (hvZ : v ∈ Z) (hp : u.val.IsPerp v.val), supOfIsPerp hp = Z.val := by
    intro u v Z huv huZ hvZ hp
    obtain ⟨W, hW_eq, huW, hvW⟩ := mk_line huv hp
    have hZW : W = Z := PartialLinear.eq_of_ne_point huv huW hvW huZ hvZ
    rw [← hW_eq, hZW]
  have hcd_eq : supOfIsPerp hc_perp_d = lcd.val := hsup_eq_line hcd hclcd hdlcd hc_perp_d
  have find_meet_in : ∀ (S : SingularSubspace P L), S.rank ≤ K.rank + 3 →
      lac.val ≤ S → lbd.val ≤ S →
      ∃ q : ResiduePoint K, q ∈ lac ∧ q ∈ lbd := by
    intro S hS_rk hlacS hlbdS
    have hinf_perp : lac.val.IsPerp lbd.val := fun x hx y hy ↦ S.collinear (hlacS hx) (hlbdS hy)
    have hsup_le : supOfIsPerp hinf_perp ≤ S := supOfIsPerp_le hinf_perp hlacS hlbdS
    have hgr := rank_supOfIsPerp_add_rank_inf_eq hinf_perp
    have hsup_rk : (supOfIsPerp hinf_perp).rank ≤ K.rank + 3 := (rank_mono hsup_le).trans hS_rk
    have hinf_rk : K.rank + 1 ≤ (lac.val ⊓ lbd.val).rank := by
      have h1 := lac.rank_eq
      have h2 := lbd.rank_eq
      omega
    have hK_lt : K < lac.val ⊓ lbd.val := lt_of_le_of_ne (le_inf lac.le lbd.le) fun h ↦ by
      have hr := congrArg SingularSubspace.rank h
      omega
    obtain ⟨⟨qval, hKq, hq_inf⟩, -⟩ := exists_covBy_of_lt hK_lt
    exact ⟨⟨qval, hKq⟩, hq_inf.trans inf_le_left, hq_inf.trans inf_le_right⟩
  have htriple_rk : ∀ {u v w : ResiduePoint K}
      (huv : u.val.IsPerp v.val) (huw : u.val.IsPerp w.val) (hvw : v.val.IsPerp w.val),
      ∃ (S : SingularSubspace P L) (huv_le : supOfIsPerp huv ≤ S)
        (hw_le : w.val ≤ S), S.rank ≤ K.rank + 3 := by
    intro u v w huv huw hvw
    have huvw : (supOfIsPerp huv).IsPerp w.val := by
      intro x hx y hy
      rcases (mem_supOfIsPerp_iff huv).mp hx with hxu | hxv |
          ⟨a, ha, b, hb, hab, l, hal, hbl, hxl⟩
      · exact huw x hxu y hy
      · exact hvw x hxv y hy
      · exact IsPolarSpace.mem_of_collinear_two hab hal hbl (huw a ha y hy).symm
          (hvw b hb y hy).symm x hxl |>.symm
    let S := supOfIsPerp huvw
    have hgr := rank_supOfIsPerp_add_rank_inf_eq huvw
    change S.rank + (supOfIsPerp huv ⊓ w.val).rank = (supOfIsPerp huv).rank + w.val.rank at hgr
    have hK_inf : K ≤ supOfIsPerp huv ⊓ w.val := le_inf (u.le.trans (le_supOfIsPerp_left huv)) w.le
    have hinf_ge : K.rank ≤ (supOfIsPerp huv ⊓ w.val).rank := rank_mono hK_inf
    have huv_rk : (supOfIsPerp huv).rank ≤ K.rank + 2 := by
      have hgr1 := rank_supOfIsPerp_add_rank_inf_eq huv
      have hK_inf1 : K.rank ≤ (u.val ⊓ v.val).rank := rank_mono (le_inf u.le v.le)
      rw [u.rank_val, v.rank_val] at hgr1
      omega
    have hS_rk : S.rank ≤ K.rank + 3 := by
      rw [w.rank_val] at hgr
      omega
    exact ⟨S, le_supOfIsPerp_left huvw, le_supOfIsPerp_right huvw, hS_rk⟩
  by_cases hpa : p = a
  · obtain ⟨S, hbcS, hdS, hS_rk⟩ := htriple_rk hb_perp_c hb_perp_d hc_perp_d
    have hcS : c.val ≤ S := (le_supOfIsPerp_right hb_perp_c).trans hbcS
    have hbS : b.val ≤ S := (le_supOfIsPerp_left hb_perp_c).trans hbcS
    have hlcdS : lcd.val ≤ S := by
      rw [← hcd_eq]
      exact supOfIsPerp_le hc_perp_d hcS hdS
    have haS : a.val ≤ S := (hpa ▸ hplcd).trans hlcdS
    have hlacS : lac.val ≤ S := by
      rw [hlac_eq]
      exact supOfIsPerp_le ha_perp_c haS hcS
    have hlbdS : lbd.val ≤ S := by
      rw [hlbd_eq]
      exact supOfIsPerp_le hb_perp_d hbS hdS
    obtain ⟨q, hqlac, hqlbd⟩ := find_meet_in S hS_rk hlacS hlbdS
    exact ⟨q, lac, lbd, halac, hclac, hblbd, hdlbd, hqlac, hqlbd⟩
  · obtain ⟨S, hacS, hdS, hS_rk⟩ := htriple_rk ha_perp_c ha_perp_d hc_perp_d
    have haS : a.val ≤ S := (le_supOfIsPerp_left ha_perp_c).trans hacS
    have hcS : c.val ≤ S := (le_supOfIsPerp_right ha_perp_c).trans hacS
    have hlcdS : lcd.val ≤ S := by
      rw [← hcd_eq]
      exact supOfIsPerp_le hc_perp_d hcS hdS
    have hpS : p.val ≤ S := hplcd.trans hlcdS
    have hap_perp : a.val.IsPerp p.val := fun x hx y hy ↦ lab.val.collinear (halab hx) (hplab hy)
    have hlab_eq : supOfIsPerp hap_perp = lab.val :=
      hsup_eq_line (Ne.symm hpa) halab hplab hap_perp
    have hlabS : lab.val ≤ S := by
      rw [← hlab_eq]
      exact supOfIsPerp_le hap_perp haS hpS
    have hbS : b.val ≤ S := hblab.trans hlabS
    have hlacS : lac.val ≤ S := by
      rw [hlac_eq]
      exact supOfIsPerp_le ha_perp_c haS hcS
    have hlbdS : lbd.val ≤ S := by
      rw [hlbd_eq]
      exact supOfIsPerp_le hb_perp_d hbS hdS
    obtain ⟨q, hqlac, hqlbd⟩ := find_meet_in S hS_rk hlacS hlbdS
    exact ⟨q, lac, lbd, halac, hclac, hblbd, hdlbd, hqlac, hqlbd⟩

include hPPS in
private lemma exists_ltFun_bot_to_K (K : SingularSubspace P L) :
    ∃ f : Fin (K.rank + 1) → SingularSubspace P L,
      (∀ i : Fin K.rank, f i.castSucc < f i.succ) ∧ f (Fin.last K.rank) = K := by
  let s₀ : CompositionSeries (SingularSubspace.Sub K) :=
    (exists_compositionSeries_Icc (M := K) (A := ⊥) (B := ⊤) bot_le).choose
  have hspec :=
    (exists_compositionSeries_Icc (M := K) (A := ⊥) (B := ⊤) bot_le).choose_spec
  have hlen : s₀.length = K.rank := by
    have hr := length_compositionSeries_eq s₀
    rw [hspec.1, hspec.2] at hr
    simpa [SingularSubspace.Sub.val_bot, SingularSubspace.Sub.val_top,
      SingularSubspace.rank_bot] using hr
  refine ⟨fun i ↦ (s₀ (i.cast (by omega))).val, fun i ↦ ?_, ?_⟩
  · exact (SingularSubspace.Sub.covBy_iff_val_covBy.mp (s₀.step ⟨i.val, by omega⟩)).lt
  · have hlast : (Fin.last K.rank).cast (by omega : K.rank + 1 = s₀.length + 1) =
        Fin.last s₀.length := by ext; simp [hlen]
    dsimp only
    rw [hlast]
    change (s₀.last).val = K
    rw [hspec.2, SingularSubspace.Sub.val_top]

include hPPS in
/-- For every singular subspace `K` with `K.rank + 2 ≤ n`, the residue
`(ResiduePoint K, ResidueLine K)` is a projective polar space of rank `n - K.rank`. -/
theorem isProjectivePolarSpace_residue (K : SingularSubspace P L) (hKn : K.rank + 2 ≤ n) :
    have := isPolarSpace_residue K hKn
    IsProjectivePolarSpace (ResiduePoint K) (ResidueLine K) (n - K.rank) := by
  have := isPolarSpace_residue K hKn
  have hVY : HasSingularVeblenYoung (ResiduePoint K) (ResidueLine K) :=
    residue_hasSingularVeblenYoung K hKn
  let e := residueSubspaceOrderIso K hKn
  refine ⟨fun c ↦ ?_, ?_⟩
  · obtain ⟨f, hf_step, hf_last⟩ := exists_ltFun_bot_to_K K
    have hK_le0 : K ≤ (e (c 0)).val := (e (c 0)).prop
    by_cases hc0 : (e (c 0)).val = K
    · let cFull : LTSeries (SingularSubspace P L) :=
        ⟨K.rank + c.length, fun i ↦
          if h : i.val ≤ K.rank then f ⟨i.val, Nat.lt_succ_of_le h⟩
          else (e (c ⟨i.val - K.rank, by omega⟩)).val, fun i ↦ ?_⟩
      · have hle := hPPS.chain_length_le cFull
        change K.rank + c.length ≤ n at hle
        omega
      · dsimp only
        simp only [Fin.val_castSucc, Fin.val_succ]
        split_ifs with h1 h2 h2
        · exact hf_step ⟨i.val, by omega⟩
        · have hi_eq : i.val = K.rank := by omega
          have hi_last : (⟨i.val, Nat.lt_succ_of_le h1⟩ : Fin (K.rank + 1)) = Fin.last K.rank := by
            ext; exact hi_eq
          have hi_one : (⟨i.val + 1 - K.rank, by omega⟩ : Fin (c.length + 1)) =
              (⟨0, by omega⟩ : Fin c.length).succ := by
            ext; change i.val + 1 - K.rank = 1; omega
          have hstep : (e (c 0)).val < (e (c (⟨0, by omega⟩ : Fin c.length).succ)).val :=
            e.strictMono (c.step ⟨0, by omega⟩)
          rw [hc0] at hstep
          rw [hi_last, hf_last, hi_one]
          exact hstep
        · omega
        · have hj : i.val - K.rank < c.length := by omega
          have hs1 : (⟨i.val - K.rank, by omega⟩ : Fin (c.length + 1)) =
              (⟨i.val - K.rank, hj⟩ : Fin c.length).castSucc := rfl
          have hs2 : (⟨i.val + 1 - K.rank, by omega⟩ : Fin (c.length + 1)) =
              (⟨i.val - K.rank, hj⟩ : Fin c.length).succ := by
            ext; change i.val + 1 - K.rank = i.val - K.rank + 1; omega
          rw [hs1, hs2]
          exact e.strictMono (c.step ⟨i.val - K.rank, hj⟩)
    · have hK_lt0 : K < (e (c 0)).val := lt_of_le_of_ne hK_le0 (Ne.symm hc0)
      let cFull : LTSeries (SingularSubspace P L) :=
        ⟨K.rank + 1 + c.length, fun i ↦
          if h : i.val ≤ K.rank then f ⟨i.val, Nat.lt_succ_of_le h⟩
          else (e (c ⟨i.val - (K.rank + 1), by omega⟩)).val, fun i ↦ ?_⟩
      · have hle := hPPS.chain_length_le cFull
        change K.rank + 1 + c.length ≤ n at hle
        omega
      · dsimp only
        simp only [Fin.val_castSucc, Fin.val_succ]
        split_ifs with h1 h2 h2
        · exact hf_step ⟨i.val, by omega⟩
        · have hi_eq : i.val = K.rank := by omega
          have hi_last : (⟨i.val, Nat.lt_succ_of_le h1⟩ : Fin (K.rank + 1)) = Fin.last K.rank := by
            ext; exact hi_eq
          have hi_zero : (⟨i.val + 1 - (K.rank + 1), by omega⟩ : Fin (c.length + 1)) = 0 := by
            ext; change i.val + 1 - (K.rank + 1) = 0; omega
          rw [hi_last, hf_last, hi_zero]
          exact hK_lt0
        · omega
        · have hj : i.val - (K.rank + 1) < c.length := by omega
          have hs1 : (⟨i.val - (K.rank + 1), by omega⟩ : Fin (c.length + 1)) =
              (⟨i.val - (K.rank + 1), hj⟩ : Fin c.length).castSucc := rfl
          have hs2 : (⟨i.val + 1 - (K.rank + 1), by omega⟩ : Fin (c.length + 1)) =
              (⟨i.val - (K.rank + 1), hj⟩ : Fin c.length).succ := by
            ext; change i.val + 1 - (K.rank + 1) = i.val - (K.rank + 1) + 1; omega
          rw [hs1, hs2]
          exact e.strictMono (c.step ⟨i.val - (K.rank + 1), hj⟩)
  · obtain ⟨M, hKM, hMmax⟩ := exists_le_isMax K
    obtain ⟨s, hs_head, hs_last⟩ :=
      exists_compositionSeries_Icc (M := M) (A := ⟨K, hKM⟩) (B := ⊤) le_top
    have hlen : s.length = n - K.rank := by
      have hr := length_compositionSeries_eq s
      rw [hs_head, hs_last] at hr
      have hMrk : M.rank = n := isMax_iff_rank_eq.mp hMmax
      change s.length + K.rank = M.rank at hr
      omega
    refine ⟨⟨s.length, fun i ↦ e.symm ⟨(s i).val, ?_⟩, fun i ↦ ?_⟩, hlen⟩
    · have := s.head_le i
      rw [hs_head] at this
      exact this
    · exact e.symm.strictMono (SingularSubspace.Sub.covBy_iff_val_covBy.mp (s.step i)).lt

end ResidueProjective

section FinitePolarSpaceAndHyperbolic

open SingularSubspace

/-- A *finite polar space of rank `n` and order `(s, ..., s, t)`* is a rank-`n` projective polar
space with `s ≥ 2`, `t ≥ 1`, every line containing `s + 1` points, and every rank-`(n - 1)`
singular subspace contained in `t + 1` maximal singular subspaces. -/
class IsFinitePolarSpace (P L : Type*) [Membership P L] (n s t : outParam ℕ) : Prop extends
    IsProjectivePolarSpace P L n where
  /-- Line parameter `s ≥ 2` (thickness: at least `3` points per line). -/
  two_le_s : 2 ≤ s
  /-- Submaximal bundle parameter `t ≥ 1`. -/
  one_le_t : 1 ≤ t
  /-- Every line has cardinality `s + 1`. -/
  line_card : ∀ l : L, Nat.card {p : P // p ∈ l} = s + 1
  /-- Every rank-`(n - 1)` singular subspace lies in `t + 1` maximal singular subspaces. -/
  submax_max_card : ∀ K : SingularSubspace P L, K.rank + 1 = n →
    Nat.card {M : SingularSubspace P L // K ≤ M ∧ IsMax M} = t + 1

private lemma exists_line_disjoint_of_residueLine {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] (K : SingularSubspace P L) (Z : ResidueLine K) :
    ∃ l : L, lineSubspace L l ≤ Z.val ∧ lineSubspace L l ⊓ K = ⊥ := by
  have hKZ_lt : K < Z.val := lt_of_le_of_ne Z.le fun h ↦ by
    have hr := congrArg SingularSubspace.rank h
    have hz := Z.rank_eq
    omega
  obtain ⟨⟨X₁, hKX₁, hX₁Z⟩, -⟩ := exists_covBy_of_lt hKZ_lt
  have hX₁Z_lt : X₁ < Z.val := lt_of_le_of_ne hX₁Z fun h ↦ by
    have hr := congrArg SingularSubspace.rank h
    have h1 := rank_succ_of_covBy hKX₁
    have hz := Z.rank_eq
    omega
  obtain ⟨x₁, hx₁X₁, hx₁K⟩ : ∃ p ∈ X₁, p ∉ K := by
    by_contra hnone; push Not at hnone; exact hKX₁.lt.not_ge hnone
  obtain ⟨y, hyZ, hyX₁⟩ : ∃ p ∈ Z.val, p ∉ X₁ := by
    by_contra hnone; push Not at hnone; exact hX₁Z_lt.not_ge hnone
  have hx₁Z : x₁ ∈ Z.val := hX₁Z hx₁X₁
  have hx₁y : x₁ ≠ y := fun h ↦ hyX₁ (h ▸ hx₁X₁)
  let l : L := IsPolarSpace.lineThrough hx₁y (Z.val.collinear hx₁Z hyZ)
  have hx₁l : x₁ ∈ l := IsPolarSpace.mem_left_lineThrough hx₁y _
  have hyl : y ∈ l := IsPolarSpace.mem_right_lineThrough hx₁y _
  refine ⟨l, fun w hw ↦ Z.val.mem_of_line hx₁y hx₁Z hyZ hx₁l hyl hw, ?_⟩
  refine eq_bot_iff.mpr fun w hw ↦ ?_
  exfalso
  obtain ⟨hwl, hwK⟩ := mem_inf.mp hw
  have hwx₁ : w ≠ x₁ := fun h ↦ hx₁K (h ▸ hwK)
  have hyX₁' : y ∈ X₁ := X₁.mem_of_line hwx₁ (hKX₁.le hwK) hx₁X₁ hwl hx₁l hyl
  exact hyX₁ hyX₁'

private noncomputable def residueLineEquivLine {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] (K : SingularSubspace P L) (Z : ResidueLine K)
    {l : L} (hlZ : lineSubspace L l ≤ Z.val) (hdisj : lineSubspace L l ⊓ K = ⊥) :
    {p : P // p ∈ l} ≃ {X : ResiduePoint K // X ∈ Z} := by
  have hex : ∀ X : {X : ResiduePoint K // X ∈ Z}, ∃! p : P, p ∈ l ∧ p ∈ X.val.val := by
    intro X
    have hinf_perp : X.val.val.IsPerp (lineSubspace L l) :=
      fun x hx y hy ↦ Z.val.collinear (X.property hx) (hlZ hy)
    have hsup_le : supOfIsPerp hinf_perp ≤ Z.val :=
      supOfIsPerp_le hinf_perp X.property hlZ
    have hgr := rank_supOfIsPerp_add_rank_inf_eq hinf_perp
    have hsup_rk : (supOfIsPerp hinf_perp).rank ≤ K.rank + 2 :=
      (rank_mono hsup_le).trans Z.rank_eq.le
    have hline_rk : (lineSubspace L l).rank = 2 := rank_lineSubspace l
    have hX_rk : X.val.val.rank = K.rank + 1 := X.val.rank_val
    have hinf_pos : 0 < (X.val.val ⊓ lineSubspace L l).rank := by omega
    have hinf_ne : X.val.val ⊓ lineSubspace L l ≠ ⊥ := rank_pos_iff_ne_bot.mp hinf_pos
    obtain ⟨p, hpX, hpl⟩ : ∃ p ∈ X.val.val, p ∈ l := by
      by_contra hnone
      push Not at hnone
      exact hinf_ne (ext fun z ↦ ⟨fun ⟨hzX, hzl⟩ ↦ absurd hzl (hnone z hzX),
        fun hz ↦ (SingularSubspace.mem_bot.mp hz).elim⟩)
    refine ⟨p, ⟨hpl, hpX⟩, fun q ⟨hql, hqX⟩ ↦ ?_⟩
    by_contra hqp
    have hlX : lineSubspace L l ≤ X.val.val :=
        fun w hw ↦ X.val.val.mem_of_line hqp hqX hpX hql hpl hw
    have hKl_perp : K.IsPerp (lineSubspace L l) :=
      fun k hk w hw ↦ X.val.val.collinear (X.val.le hk) (hlX hw)
    have hgr' := rank_supOfIsPerp_add_rank_inf_eq hKl_perp
    have hsup_le' : supOfIsPerp hKl_perp ≤ X.val.val := supOfIsPerp_le hKl_perp X.val.le hlX
    have hsup_rk' : (supOfIsPerp hKl_perp).rank ≤ K.rank + 1 :=
      (rank_mono hsup_le').trans hX_rk.le
    have hinf_zero : (K ⊓ lineSubspace L l).rank = 0 := by
      rw [inf_comm, hdisj, SingularSubspace.rank_bot]
    omega
  have hKp_isPerp : ∀ p : {p : P // p ∈ l}, K.IsPerp (pointSubspace L p.val) :=
    fun p k hk _ hu ↦ (mem_pointSubspace_iff (L :=
        L)).mp hu ▸ Z.val.collinear (Z.le hk) (hlZ p.property)
  refine
    { toFun := fun p ↦ ⟨⟨joinPoint K p.val (fun k hk ↦ Z.val.collinear (Z.le hk) (hlZ p.property)),
        covBy_supOfIsPerp_pointSubspace (fun hpK ↦ SingularSubspace.mem_bot.mp (hdisj ▸
          mem_inf.mpr ⟨p.property, hpK⟩)) (hKp_isPerp p)⟩,
        supOfIsPerp_le (hKp_isPerp p) Z.le (pointSubspace_le_iff.mpr (hlZ p.property))⟩
      invFun := fun X ↦ ⟨(hex X).choose, (hex X).choose_spec.1.1⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        exact ((hex _).choose_spec.2 p.val ⟨p.property, le_supOfIsPerp_right
            (hKp_isPerp p) rfl⟩).symm
      right_inv := fun X ↦ by
        apply Subtype.ext
        apply ResiduePoint.ext
        let p := (hex X).choose
        have hp_spec : p ∈ l ∧ p ∈ X.val.val := (hex X).choose_spec.1
        have hpK : p ∉ K := fun hpK ↦ SingularSubspace.mem_bot.mp (hdisj ▸
          mem_inf.mpr ⟨hp_spec.1, hpK⟩)
        exact joinPoint_eq_of_covBy X.val.covBy hp_spec.2 hpK }

private lemma rank_residueSubspaceOrderIso {P L : Type*} [Membership P L] {n : ℕ}
    [hPPS : IsProjectivePolarSpace P L n] (K : SingularSubspace P L) (hKn : K.rank + 2 ≤ n)
    (U : SingularSubspace (ResiduePoint K) (ResidueLine K)) :
    have := isPolarSpace_residue K hKn
    have := isProjectivePolarSpace_residue K hKn
    ((residueSubspaceOrderIso K hKn U).val).rank = K.rank + U.rank := by
  have := isPolarSpace_residue K hKn
  have := isProjectivePolarSpace_residue K hKn
  let e := residueSubspaceOrderIso K hKn
  obtain ⟨s, hs_head, hs_last⟩ :=
    exists_compositionSeries_Icc (M := U) (A := ⊥) (B := ⊤) bot_le
  have hs_len : s.length = U.rank := by
    have hr := length_compositionSeries_eq s
    rw [hs_head, hs_last] at hr
    simpa [SingularSubspace.Sub.val_bot, SingularSubspace.Sub.val_top,
      SingularSubspace.rank_bot] using hr
  have hstep : ∀ i : Fin (s.length + 1), (e (s i).val).val.rank = K.rank + i.val := by
    intro i
    rcases i with ⟨i, hi⟩
    induction i with
    | zero =>
      have hs0 : (s ⟨0, hi⟩).val = (s.head).val := rfl
      rw [hs0, hs_head]
      have he_bot : (e (⊥ : SingularSubspace.Sub U).val).val = K := by
        rw [SingularSubspace.Sub.val_bot]
        exact le_antisymm (fun p hp ↦ by
          rcases hp with hpK | ⟨X, hX, _⟩
          · exact hpK
          · exact (SingularSubspace.mem_bot.mp hX).elim) (e ⊥).prop
      rw [he_bot, Nat.add_zero]
    | succ k ih =>
      have hcov : (s ⟨k, by omega⟩).val ⋖ (s ⟨k + 1, hi⟩).val :=
        SingularSubspace.Sub.covBy_iff_val_covBy.mp (s.step ⟨k, by omega⟩)
      have hcov' : e (s ⟨k, by omega⟩).val ⋖ e (s ⟨k + 1, hi⟩).val := by
        refine ⟨e.strictMono hcov.lt, fun Z h1 h2 ↦ ?_⟩
        have h1' : (s ⟨k, by omega⟩).val < e.symm Z := by
          simpa [e.symm_apply_apply] using e.symm.strictMono h1
        have h2' : e.symm Z < (s ⟨k + 1, hi⟩).val := by
          simpa [e.symm_apply_apply] using e.symm.strictMono h2
        exact hcov.2 h1' h2'
      have hcov_sub : (e (s ⟨k, by omega⟩).val).val ⋖ (e (s ⟨k + 1, hi⟩).val).val := by
        refine ⟨hcov'.lt, fun Z h1 h2 ↦ ?_⟩
        exact hcov'.2 (c := ⟨Z, (e (s ⟨k, by omega⟩).val).prop.trans h1.le⟩) h1 h2
      have hsucc := rank_succ_of_covBy hcov_sub
      have hprev : (e (s ⟨k, by omega⟩).val).val.rank = K.rank + k := ih (by omega)
      change (e (s ⟨k + 1, hi⟩).val).val.rank = K.rank + (k + 1)
      omega
  have hlast := hstep (Fin.last s.length)
  have hlast_eq : s (Fin.last s.length) = ⊤ := hs_last
  rw [hlast_eq, SingularSubspace.Sub.val_top] at hlast
  simpa [Fin.val_last, hs_len] using hlast

/-- For every singular subspace `K` with `K.rank + 2 ≤ n`, the residue
`(ResiduePoint K, ResidueLine K)` of a finite polar space of rank `n` and order `(s, ..., s, t)`
is a finite polar space of rank `n - K.rank` and order `(s, ..., s, t)`. -/
theorem isFinitePolarSpace_residue {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] (K : SingularSubspace P L) (hKn : K.rank + 2 ≤ n) :
    have := isPolarSpace_residue K hKn
    IsFinitePolarSpace (ResiduePoint K) (ResidueLine K) (n - K.rank) s t := by
  have := isPolarSpace_residue K hKn
  have := isProjectivePolarSpace_residue K hKn
  refine ⟨hFPS.two_le_s, hFPS.one_le_t, fun Z ↦ ?_, fun H' hH' ↦ ?_⟩
  · obtain ⟨l, hlZ, hdisj⟩ := exists_line_disjoint_of_residueLine K Z
    rw [← Nat.card_congr (residueLineEquivLine K Z hlZ hdisj)]
    exact hFPS.line_card l
  · let e := residueSubspaceOrderIso K hKn
    let H := (e H').val
    have hH_rk : H.rank + 1 = n := by
      have hr := rank_residueSubspaceOrderIso K hKn H'
      change H.rank = K.rank + H'.rank at hr
      omega
    have he_iso :
        {M' : SingularSubspace (ResiduePoint K) (ResidueLine K) // H' ≤ M' ∧ IsMax M'} ≃
          {M : SingularSubspace P L // H ≤ M ∧ IsMax M} :=
      { toFun := fun M' ↦ ⟨(e M'.val).val, e.monotone M'.property.1, fun X hMX ↦ by
          have hKX : K ≤ X := (e M'.val).prop.trans hMX
          have hle : M'.val ≤ e.symm ⟨X, hKX⟩ := e.le_symm_apply.mpr hMX
          exact (e.symm_apply_le.mp (M'.property.2 hle))⟩
        invFun := fun M ↦ ⟨e.symm ⟨M.val, (e H').prop.trans M.property.1⟩,
          e.le_symm_apply.mpr M.property.1, fun X' hX' ↦ by
            have hle : M.val ≤ (e X').val := e.symm_apply_le.mp hX'
            exact e.le_symm_apply.mpr (M.property.2 hle)⟩
        left_inv := fun M' ↦ Subtype.ext (e.symm_apply_apply M'.val)
        right_inv := fun M ↦ Subtype.ext
          (congrArg (fun Y : { Y : SingularSubspace P L // K ≤ Y } ↦ Y.val)
            (e.apply_symm_apply ⟨M.val, (e H').prop.trans M.property.1⟩)) }
    rw [Nat.card_congr he_iso]
    exact hFPS.submax_max_card H hH_rk

/-- The *hyperbolic line* spanned by two points `x` and `y`: the double orthogonal complement
`{x, y}^{⊥⊥}`. -/
@[expose] def hyperbolicLine {P : Type*} (L : Type*) [Membership P L] (x y : P) : Set P :=
  setPerp L (setPerp L {x, y})

/-- Definitional unfolding of `PolarSpace.hyperbolicLine`. -/
theorem hyperbolicLine_def {P : Type*} (L : Type*) [Membership P L] (x y : P) :
    hyperbolicLine L x y = setPerp L (setPerp L {x, y}) := rfl

/-- Membership characterization for `PolarSpace.hyperbolicLine`. -/
@[simp, grind =] theorem mem_hyperbolicLine_iff {P : Type*} (L : Type*) [Membership P L]
    {x y z : P} :
    z ∈ hyperbolicLine L x y ↔ ∀ w : P, Collinear L x w → Collinear L y w → Collinear L z w := by
  simp only [hyperbolicLine, mem_setPerp_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h w hxw hyw ↦ (h w fun u hu ↦ ?_).symm, fun h w hw ↦
    (h w (hw x (Or.inl rfl)) (hw y (Or.inr rfl))).symm⟩
  rcases hu with rfl | rfl
  · exact hxw
  · exact hyw

/-- Left endpoint lies in `hyperbolicLine L x y`. -/
theorem mem_hyperbolicLine_left {P : Type*} (L : Type*) [Membership P L] (x y : P) :
    x ∈ hyperbolicLine L x y :=
  fun _ hw ↦ (hw x (Set.mem_insert x {y})).symm

/-- Right endpoint lies in `hyperbolicLine L x y`. -/
theorem mem_hyperbolicLine_right {P : Type*} (L : Type*) [Membership P L] (x y : P) :
    y ∈ hyperbolicLine L x y :=
  fun _ hw ↦ (hw y (Set.mem_insert_of_mem x rfl)).symm

/-- When `P` is finite and `x ≠ y`, the hyperbolic line `{x, y}^{⊥⊥}` has cardinality at least
`2`. -/
theorem two_le_natCard_hyperbolicLine {P : Type*} (L : Type*) [Membership P L] [Finite P]
    {x y : P} (hxy : x ≠ y) : 2 ≤ Nat.card (hyperbolicLine L x y) := by
  let f : Fin 2 → hyperbolicLine L x y :=
    ![⟨x, mem_hyperbolicLine_left L x y⟩, ⟨y, mem_hyperbolicLine_right L x y⟩]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg Subtype.val hij) hxy
    · exact absurd (congrArg Subtype.val hij).symm hxy
    · rfl
  simpa using Nat.card_le_card_of_injective f hinj

/-- A polar space `(P, L)` has *hyperbolic order* `h` if `2 ≤ h` and every pair of distinct
non-collinear points generates a hyperbolic line of cardinality `h`. -/
def HasHyperbolicOrder (P L : Type*) [Membership P L] (h : ℕ) : Prop :=
  2 ≤ h ∧ ∀ ⦃x y : P⦄, x ≠ y → ¬ Collinear L x y → Nat.card (hyperbolicLine L x y) = h

/-- Unfolding characterization of `PolarSpace.HasHyperbolicOrder`. -/
@[simp, grind =] theorem hasHyperbolicOrder_iff {P L : Type*} [Membership P L] {h : ℕ} :
    HasHyperbolicOrder P L h ↔
      2 ≤ h ∧ ∀ ⦃x y : P⦄, x ≠ y → ¬ Collinear L x y → Nat.card (hyperbolicLine L x y) = h :=
  Iff.rfl

end FinitePolarSpaceAndHyperbolic

end PolarSpace

