module

public import PaperLib.RingTheory.UnimodularRow.BassStableRange
public import TauCeti.RingTheory.Jacobson.Semiperfect

import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Bass Stable Range One for Noncommutative Semisimple, Semilocal, and Artinian Rings

This module extends Bass stable range one (`Ring.HasStableRangeOne` from
`PaperLib.RingTheory.KrullSchmidt.PowerCancellation`, equivalently `Ring.HasStableRange 1` from
`PaperLib.RingTheory.UnimodularRow.BassStableRange`) beyond commutative rings to arbitrary
noncommutative semisimple rings, rings with semisimple Jacobson quotient (noncommutative semilocal
rings), semiperfect rings, semiprimary rings, left and right Artinian rings, and finite rings.

The proof for a noncommutative semisimple ring $R$ follows Bass's isotypic-component argument
without appealing to Artin–Wedderburn classification: given a left ideal $J \le R$ with
$R x + J = R$, Artinian minimality reduces the problem to absorbing a single simple left ideal
$M \le J$ disjoint from $R x + K'$; right multiplication by $x$ restricts to a non-surjective,
hence non-injective, endomorphism of the $M$-isotypic component of $R$, producing a simple left
ideal $K_0 \cong_R M$ annihilated by right multiplication by $x$, and projecting $1$ onto $K_0$
transports an element $y_0 \in M$ satisfying $R x + M \le R (x + y_0)$.

## Main declarations

- **Left and right ideal characterizations of Bass stable range one**:
  `Ring.HasStableRangeOne.exists_mem_isUnit_add_of_span_sup_eq_top`,
  `Ring.hasStableRangeOne_iff_forall_span_sup_eq_top`,
  `Ring.HasStableRangeOne.exists_op_mem_isUnit_add_of_span_sup_eq_top`,
  `Ring.hasStableRangeOne_iff_forall_op_span_sup_eq_top`.
- **Bass stable range one for noncommutative semisimple rings**:
  `Ring.exists_mem_isUnit_add_of_isSemisimpleRing`,
  `Ring.HasStableRangeOne.of_isSemisimpleRing`.
- **Extension to semilocal, semiperfect, semiprimary, Artinian, and finite rings**:
  `Ring.HasStableRangeOne.of_isSemisimpleRing_quotient_jacobson`,
  `Ring.HasStableRangeOne.of_isSemiperfectRing`,
  `Ring.HasStableRangeOne.of_isSemiprimaryRing`,
  `Ring.HasStableRangeOne.of_isArtinianRing_noncomm`,
  `Ring.HasStableRangeOne.of_isArtinianRing_mulOpposite`,
  `Ring.HasStableRangeOne.of_finite`,
  `Ring.HasStableRange.one_of_isSemisimpleRing_quotient_jacobson`,
  `Ring.HasStableRange.one_of_isArtinianRing_noncomm`,
  `Ring.HasStableRange.one_of_finite`.
- **Concrete `[Nontrivial]` noncommutative positive and negative witnesses**:
  `Ring.hasStableRangeOne_matrix_fin_two_rat`,
  `Ring.exists_mul_ne_mul_matrix_fin_two_rat`,
  `Ring.hasStableRangeOne_matrix_fin_two_zmod_two`,
  `Ring.not_hasStableRangeOne_matrix_fin_two_int`.
-/

public section

universe u

namespace Ring

/-! ### Left and right ideal characterizations of Bass stable range one -/

section IdealCharacterization

/-- Left ideal form of Bass stable range one: over any semiring $R$ with `Ring.HasStableRangeOne R`,
whenever $R x + J = R$ for an element $x \in R$ and a left ideal $J \le R$, there exists $y \in J$
such that $x + y$ is a two-sided unit. -/
theorem HasStableRangeOne.exists_mem_isUnit_add_of_span_sup_eq_top {R : Type u} [Semiring R]
    [HasStableRangeOne R] {x : R} {J : Ideal R} (h : Ideal.span ({x} : Set R) ⊔ J = ⊤) :
    ∃ y ∈ J, IsUnit (x + y) := by
  have h1 : (1 : R) ∈ Ideal.span ({x} : Set R) ⊔ J := h ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp h1 with ⟨w, hw, b, hb, hwb⟩
  rcases Ideal.mem_span_singleton'.mp hw with ⟨r, rfl⟩
  obtain ⟨y, hy⟩ := HasStableRangeOne.exists_isUnit_add_mul hwb
  exact ⟨y * b, J.mul_mem_left y hb, hy⟩

/-- Ideal-theoretic characterization of `Ring.HasStableRangeOne`: a semiring $R$ has Bass stable
range one if and only if whenever $R x + J = R$ for $x \in R$ and a left ideal $J \le R$, there
exists $y \in J$ such that $x + y$ is a unit. -/
theorem hasStableRangeOne_iff_forall_span_sup_eq_top {R : Type u} [Semiring R] :
    HasStableRangeOne R ↔
      ∀ (x : R) (J : Ideal R),
        Ideal.span ({x} : Set R) ⊔ J = ⊤ → ∃ y ∈ J, IsUnit (x + y) := by
  refine ⟨fun _ _ _ h ↦ HasStableRangeOne.exists_mem_isUnit_add_of_span_sup_eq_top h,
    fun h ↦ ?_⟩
  refine hasStableRangeOne_iff.mpr fun a b x hab ↦ ?_
  have htop : Ideal.span ({a} : Set R) ⊔ Ideal.span ({b} : Set R) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hab]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩)
      (Ideal.mem_span_singleton_self b)
  obtain ⟨z, hz, hu⟩ := h a (Ideal.span ({b} : Set R)) htop
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨y, hu⟩

/-- Right ideal form of Bass stable range one: over any ring $R$ with `Ring.HasStableRangeOne R`,
whenever $x R + K = R$ (modeled as `Ideal.span {MulOpposite.op x} ⊔ K = ⊤` in
$R^{\mathrm{op}}$), there exists $y \in R$ with `MulOpposite.op y ∈ K` such that $x + y$ is a
two-sided unit. -/
theorem HasStableRangeOne.exists_op_mem_isUnit_add_of_span_sup_eq_top {R : Type u} [Ring R]
    [HasStableRangeOne R] {x : R} {K : Ideal Rᵐᵒᵖ}
    (h : Ideal.span ({MulOpposite.op x} : Set Rᵐᵒᵖ) ⊔ K = ⊤) :
    ∃ y : R, MulOpposite.op y ∈ K ∧ IsUnit (x + y) := by
  obtain ⟨z, hz, hu⟩ :=
    HasStableRangeOne.exists_mem_isUnit_add_of_span_sup_eq_top (R := Rᵐᵒᵖ) h
  refine ⟨z.unop, by simpa only [MulOpposite.op_unop] using hz, ?_⟩
  rw [← isUnit_op, MulOpposite.op_add, MulOpposite.op_unop]
  exact hu

/-- Opposite-ideal characterization of `Ring.HasStableRangeOne` over any ring $R$: $R$ has Bass
stable range one if and only if every right-ideal equation $x R + K = R$ admits $y \in R$ with
`MulOpposite.op y ∈ K` and $x + y \in R^\times$. -/
theorem hasStableRangeOne_iff_forall_op_span_sup_eq_top {R : Type u} [Ring R] :
    HasStableRangeOne R ↔
      ∀ (x : R) (K : Ideal Rᵐᵒᵖ),
        Ideal.span ({MulOpposite.op x} : Set Rᵐᵒᵖ) ⊔ K = ⊤ →
          ∃ y : R, MulOpposite.op y ∈ K ∧ IsUnit (x + y) := by
  refine ⟨fun _ _ _ h ↦ HasStableRangeOne.exists_op_mem_isUnit_add_of_span_sup_eq_top h,
    fun h ↦ ?_⟩
  rw [← hasStableRangeOne_mulOpposite_iff, hasStableRangeOne_iff_forall_span_sup_eq_top]
  intro X K hK
  obtain ⟨y, hyK, hu⟩ := h X.unop K (by simpa only [MulOpposite.op_unop] using hK)
  exact ⟨MulOpposite.op y, hyK, by
    simpa only [MulOpposite.op_add, MulOpposite.op_unop] using hu.op⟩

end IdealCharacterization

/-! ### Bass stable range one for noncommutative semisimple rings -/

section Semisimple

/-- Absorption of a disjoint simple left ideal in a semisimple ring: if $R$ is semisimple, $M$ is a
simple left ideal disjoint from a left ideal $W$ containing $R x$, then there exists $y_0 \in M$
such that $R x + M \le R (x + y_0)$. -/
private lemma exists_mem_span_sup_of_disjoint_simple {R : Type u} [Ring R] [IsSemisimpleRing R]
    {x : R} {W M : Ideal R} [IsSimpleModule R M] (hdisj : Disjoint W M)
    (hxW : Ideal.span ({x} : Set R) ≤ W) :
    ∃ y₀ ∈ M, Ideal.span ({x} : Set R) ⊔ M ≤ Ideal.span ({x + y₀} : Set R) := by
  let f : Module.End R R := LinearMap.mulRight R x
  let I₀ : Submodule R R := isotypicComponent R R M
  have hinv : I₀ ≤ Submodule.comap f I₀ :=
    Submodule.IsFullyInvariant.isotypicComponent R R M f
  let f₀ : I₀ →ₗ[R] I₀ := LinearMap.restrict f hinv
  have hnsurj : ¬ Function.Surjective f₀ := by
    intro hsurj
    have hMne : M ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial R M)
    obtain ⟨m, hmM, hm0⟩ := (Submodule.ne_bot_iff M).mp hMne
    obtain ⟨s, hs⟩ := hsurj ⟨m, M.le_isotypicComponent hmM⟩
    have hfx : (s : R) * x = m := congrArg Subtype.val hs
    have hmW : m ∈ W := hxW (Ideal.mem_span_singleton'.mpr ⟨s, hfx⟩)
    exact hm0 (Disjoint.le_bot hdisj ⟨hmW, hmM⟩)
  have hninj : ¬ Function.Injective f₀ :=
    fun hinj ↦ hnsurj (IsArtinian.bijective_of_injective_endomorphism f₀ hinj).2
  have hker_ne : LinearMap.ker f₀ ≠ ⊥ := mt LinearMap.ker_eq_bot.mp hninj
  let N : Ideal R := (LinearMap.ker f₀).map I₀.subtype
  have hN_ne : N ≠ ⊥ := by
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff (LinearMap.ker f₀)).mp hker_ne
    exact (Submodule.ne_bot_iff N).mpr
      ⟨I₀.subtype u, Submodule.mem_map_of_mem hu, fun h0 ↦ hu0 (I₀.subtype_injective h0)⟩
  have hNI₀ : N ≤ I₀ := I₀.map_subtype_le _
  obtain ⟨K₀, hK₀N, hK₀simple⟩ :=
    (IsSemisimpleModule.eq_bot_or_exists_simple_le N).resolve_left hN_ne
  obtain ⟨φ⟩ :=
    isIsotypicOfType_submodule_iff.mp (IsIsotypicOfType.isotypicComponent R R M) K₀
      (hK₀N.trans hNI₀)
  obtain ⟨L, hKL⟩ := exists_isCompl K₀
  let g : R →ₗ[R] R := M.subtype ∘ₗ φ.toLinearMap ∘ₗ K₀.projectionOnto L hKL
  refine ⟨g 1, (φ (K₀.projectionOnto L hKL 1)).property, sup_le ?_ ?_⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have htop : (1 : R) ∈ K₀ ⊔ L := hKL.sup_eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp htop with ⟨k₁, hk₁, l₁, hl₁, hkl₁⟩
    obtain ⟨s₁, hs₁, rfl⟩ := hK₀N hk₁
    have hk₁x : (s₁ : R) * x = 0 := congrArg Subtype.val hs₁
    have hkl₁' : (s₁ : R) + l₁ = 1 := hkl₁
    have hl₁y : l₁ * g 1 = 0 := by
      have hgl : g l₁ = 0 := by
        simp [g, Submodule.projectionOnto_apply_right hKL ⟨l₁, hl₁⟩]
      have hsmul : g (l₁ • (1 : R)) = l₁ • g 1 := map_smul g l₁ 1
      simpa [smul_eq_mul, hgl] using hsmul.symm
    refine Ideal.mem_span_singleton'.mpr ⟨l₁, ?_⟩
    calc l₁ * (x + g 1) = l₁ * x + l₁ * g 1 := mul_add l₁ x (g 1)
      _ = (s₁ : R) * x + l₁ * x := by rw [hl₁y, add_zero, hk₁x, zero_add]
      _ = ((s₁ : R) + l₁) * x := (add_mul _ _ _).symm
      _ = x := by rw [hkl₁', one_mul]
  · intro m hm
    let k : K₀ := φ.symm ⟨m, hm⟩
    obtain ⟨s, hs, hsk⟩ := hK₀N k.property
    have hkx : (k : R) * x = 0 := by
      have hsk' : (s : R) = (k : R) := hsk
      rw [← hsk']
      exact congrArg Subtype.val hs
    have hky : (k : R) * g 1 = m := by
      have hgk : g (k : R) = m := by
        simp [g, k, Submodule.projectionOnto_apply_left hKL]
      have hsmul : g ((k : R) • (1 : R)) = (k : R) • g 1 := map_smul g (k : R) 1
      simpa [smul_eq_mul, hgk] using hsmul.symm
    exact Ideal.mem_span_singleton'.mpr ⟨k, by rw [mul_add, hkx, hky, zero_add]⟩

/-- **Bass's stable range one theorem for noncommutative semisimple rings (ideal form)**: for any
(not necessarily commutative) semisimple ring $R$, element $x \in R$, and left ideal $J \le R$
satisfying $R x + J = R$, there exists $y \in J$ such that $x + y$ is a two-sided unit. -/
theorem exists_mem_isUnit_add_of_isSemisimpleRing {R : Type u} [Ring R] [IsSemisimpleRing R]
    {x : R} {J : Ideal R} (h : Ideal.span ({x} : Set R) ⊔ J = ⊤) :
    ∃ y ∈ J, IsUnit (x + y) := by
  by_contra hno
  let bad : Set (Ideal R) :=
    {K : Ideal R |
      ∃ z : R, Ideal.span ({z} : Set R) ⊔ K = ⊤ ∧ ∀ y ∈ K, ¬ IsUnit (z + y)}
  obtain ⟨J₀, ⟨x₀, htop₀, hno₀⟩, hmin⟩ :=
    IsArtinian.set_has_minimal bad ⟨J, x, h, fun y hy hu ↦ hno ⟨y, hy, hu⟩⟩
  have hJ₀_ne : J₀ ≠ ⊥ := by
    rintro rfl
    rw [sup_bot_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton'] at htop₀
    rcases htop₀ with ⟨r, hrx₀⟩
    exact hno₀ 0 (zero_mem _) (by simpa using isUnit_iff_exists_inv'.mpr ⟨r, hrx₀⟩)
  obtain ⟨M, hMJ₀, hMsimple⟩ :=
    (IsSemisimpleModule.eq_bot_or_exists_simple_le J₀).resolve_left hJ₀_ne
  obtain ⟨C, hMC⟩ := exists_isCompl (M.comap J₀.subtype)
  let K' : Ideal R := C.map J₀.subtype
  have hMK'_sup : M ⊔ K' = J₀ := by
    have hsup := congrArg (Submodule.map J₀.subtype) hMC.sup_eq_top
    rw [Submodule.map_sup, Submodule.map_comap_eq, Submodule.range_subtype,
      inf_of_le_right hMJ₀, Submodule.map_top, Submodule.range_subtype] at hsup
    exact hsup
  have hK'_lt : K' < J₀ := by
    refine lt_of_le_of_ne (J₀.map_subtype_le C) fun heq ↦ ?_
    have hMne : M ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial R M)
    obtain ⟨m, hmM, hm0⟩ := (Submodule.ne_bot_iff M).mp hMne
    have hmK' : m ∈ K' := heq ▸ hMJ₀ hmM
    rcases Submodule.mem_map.mp hmK' with ⟨c, hcC, hcm⟩
    have hcM : c ∈ M.comap J₀.subtype := by
      rw [Submodule.mem_comap]
      simpa [hcm] using hmM
    have hc0 : c = 0 := Disjoint.le_bot hMC.disjoint ⟨hcM, hcC⟩
    exact hm0 (by simpa [hc0] using hcm.symm)
  let W : Ideal R := Ideal.span ({x₀} : Set R) ⊔ K'
  by_cases hMW : M ≤ W
  · have hWtop : W = ⊤ := by
      calc W = M ⊔ W := (sup_eq_right.mpr hMW).symm
        _ = Ideal.span ({x₀} : Set R) ⊔ (M ⊔ K') := by simp only [W]; ac_rfl
        _ = Ideal.span ({x₀} : Set R) ⊔ J₀ := by rw [hMK'_sup]
        _ = ⊤ := htop₀
    exact hmin K' ⟨x₀, hWtop, fun y hy ↦ hno₀ y (hK'_lt.le hy)⟩ hK'_lt
  · have hAtom : IsAtom M := isSimpleModule_iff_isAtom.mp hMsimple
    have hdisj : Disjoint W M :=
      disjoint_iff.mpr ((hAtom.le_iff.mp inf_le_right).resolve_right
        fun hMW_eq ↦ hMW (hMW_eq ▸ inf_le_left))
    obtain ⟨y₀, hy₀M, hle⟩ := exists_mem_span_sup_of_disjoint_simple hdisj le_sup_left
    have htop' : Ideal.span ({x₀ + y₀} : Set R) ⊔ K' = ⊤ := top_unique <| by
      calc (⊤ : Ideal R) = Ideal.span ({x₀} : Set R) ⊔ (M ⊔ K') := by rw [hMK'_sup, htop₀]
        _ = (Ideal.span ({x₀} : Set R) ⊔ M) ⊔ K' := by ac_rfl
        _ ≤ Ideal.span ({x₀ + y₀} : Set R) ⊔ K' := sup_le_sup_right hle K'
    have hnot_bad : K' ∉ bad := fun hk ↦ hmin K' hk hK'_lt
    have hex : ∃ y' ∈ K', IsUnit ((x₀ + y₀) + y') := by
      by_contra hno'
      exact hnot_bad ⟨x₀ + y₀, htop', fun y' hy' hu ↦ hno' ⟨y', hy', hu⟩⟩
    rcases hex with ⟨y', hy'K', hu⟩
    exact hno₀ (y₀ + y') (add_mem (hMJ₀ hy₀M) (hK'_lt.le hy'K')) (by rwa [← add_assoc])

/-- Every (not necessarily commutative) semisimple ring has Bass stable range one. -/
theorem HasStableRangeOne.of_isSemisimpleRing {R : Type u} [Ring R] [IsSemisimpleRing R] :
    HasStableRangeOne R :=
  hasStableRangeOne_iff_forall_span_sup_eq_top.mpr fun _ _ h ↦
    exists_mem_isUnit_add_of_isSemisimpleRing h

end Semisimple

/-! ### Semilocal, semiperfect, semiprimary, Artinian, and finite rings -/

section SemilocalArtinianFinite

/-- **Bass's theorem for noncommutative semilocal rings**: every ring $R$ whose Jacobson quotient
$R / \mathcal{J}(R)$ is semisimple has Bass stable range one. -/
theorem HasStableRangeOne.of_isSemisimpleRing_quotient_jacobson {R : Type u} [Ring R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] : HasStableRangeOne R :=
  hasStableRangeOne_quotient_jacobson_iff.mp HasStableRangeOne.of_isSemisimpleRing

/-- Every semiperfect ring has Bass stable range one. -/
theorem HasStableRangeOne.of_isSemiperfectRing {R : Type u} [Ring R]
    [TauCeti.IsSemiperfectRing R] : HasStableRangeOne R :=
  HasStableRangeOne.of_isSemisimpleRing_quotient_jacobson

/-- Every semiprimary ring has Bass stable range one. -/
theorem HasStableRangeOne.of_isSemiprimaryRing {R : Type u} [Ring R] [IsSemiprimaryRing R] :
    HasStableRangeOne R :=
  HasStableRangeOne.of_isSemisimpleRing_quotient_jacobson

/-- Every (not necessarily commutative) left Artinian ring has Bass stable range one. -/
theorem HasStableRangeOne.of_isArtinianRing_noncomm {R : Type u} [Ring R] [IsArtinianRing R] :
    HasStableRangeOne R :=
  HasStableRangeOne.of_isSemiprimaryRing

/-- Every (not necessarily commutative) right Artinian ring (i.e., `IsArtinianRing Rᵐᵒᵖ`) has
Bass stable range one. -/
theorem HasStableRangeOne.of_isArtinianRing_mulOpposite {R : Type u} [Ring R]
    [IsArtinianRing Rᵐᵒᵖ] : HasStableRangeOne R :=
  hasStableRangeOne_mulOpposite_iff.mp HasStableRangeOne.of_isArtinianRing_noncomm

/-- Every finite (not necessarily commutative) ring has Bass stable range one. -/
theorem HasStableRangeOne.of_finite {R : Type u} [Ring R] [Finite R] :
    HasStableRangeOne R :=
  have : IsArtinianRing R := isArtinian_of_finite
  HasStableRangeOne.of_isArtinianRing_noncomm

/-- Every ring $R$ whose Jacobson quotient $R / \mathcal{J}(R)$ is semisimple satisfies
`Ring.HasStableRange 1 R`. -/
theorem HasStableRange.one_of_isSemisimpleRing_quotient_jacobson {R : Type u} [Ring R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] : HasStableRange 1 R :=
  have : HasStableRangeOne R := HasStableRangeOne.of_isSemisimpleRing_quotient_jacobson
  HasStableRange.of_hasStableRangeOne

/-- Every (not necessarily commutative) left Artinian ring satisfies `Ring.HasStableRange 1 R`. -/
theorem HasStableRange.one_of_isArtinianRing_noncomm {R : Type u} [Ring R] [IsArtinianRing R] :
    HasStableRange 1 R :=
  HasStableRange.one_of_isSemisimpleRing_quotient_jacobson

/-- Every finite (not necessarily commutative) ring satisfies `Ring.HasStableRange 1 R`. -/
theorem HasStableRange.one_of_finite {R : Type u} [Ring R] [Finite R] :
    HasStableRange 1 R :=
  have : HasStableRangeOne R := HasStableRangeOne.of_finite
  HasStableRange.of_hasStableRangeOne

end SemilocalArtinianFinite

/-! ### Concrete `[Nontrivial]` noncommutative positive and negative witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` noncommutative semisimple witness: the matrix ring
$\mathrm{M}_2(\mathbb{Q})$ has Bass stable range one. -/
theorem hasStableRangeOne_matrix_fin_two_rat :
    HasStableRangeOne (Matrix (Fin 2) (Fin 2) ℚ) :=
  HasStableRangeOne.of_isSemisimpleRing

/-- Explicit noncommutativity witness for $\mathrm{M}_2(\mathbb{Q})$: the matrix units $E_{0, 1}$
and $E_{1, 0}$ do not commute. -/
theorem exists_mul_ne_mul_matrix_fin_two_rat :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℚ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [A, B, Matrix.mul_apply] at h00

/-- Concrete `[Nontrivial]` finite noncommutative witness: the finite matrix ring
$\mathrm{M}_2(\mathbb{Z} / 2\mathbb{Z})$ has Bass stable range one. -/
theorem hasStableRangeOne_matrix_fin_two_zmod_two :
    HasStableRangeOne (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  HasStableRangeOne.of_finite

/-- Concrete `[Nontrivial]` noncommutative negative witness: the matrix ring
$\mathrm{M}_2(\mathbb{Z})$ fails Bass stable range one, since
$\mathrm{diag}(3, 1)\,\mathrm{diag}(2, 1) + \mathrm{diag}(-5, 0) = I_2$ yet
$\det(\mathrm{diag}(2, 1) + Y\,\mathrm{diag}(-5, 0)) = 2 - 5 Y_{0, 0} \ne \pm 1$ for every
$Y \in \mathrm{M}_2(\mathbb{Z})$. -/
theorem not_hasStableRangeOne_matrix_fin_two_int :
    ¬ HasStableRangeOne (Matrix (Fin 2) (Fin 2) ℤ) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -5 else 0
  let X : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 3 else if i = 1 ∧ j = 1 then 1 else 0
  have hXAB : X * A + B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, X, Matrix.mul_apply]
  obtain ⟨Y, hY⟩ := h.exists_isUnit_add_mul hXAB
  have hdet_unit : IsUnit (Matrix.det (A + Y * B)) := hY.map Matrix.detMonoidHom
  have hdet : Matrix.det (A + Y * B) = 2 - 5 * Y 0 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, A, B, Fin.sum_univ_two,
      Fin.isValue, and_self, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, false_and,
      mul_zero, add_zero, zero_add, zero_mul, mul_one, mul_neg]
    ring
  rw [hdet] at hdet_unit
  rcases Int.isUnit_iff.mp hdet_unit with h1 | h1 <;> omega

end Witnesses

end Ring
