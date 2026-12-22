module

public import PaperLib.Combinatorics.Configuration.DesarguesPlane

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Left-Affine Coordinate Planes over Arbitrary Division Rings

Constructs the combinatorial affine plane `(D × D, LeftAffineLine D)` over an arbitrary
(not necessarily commutative) division ring `D` (`Configuration.LeftAffineLine`), proves it is a
Desarguesian affine plane (`Configuration.isDesarguesian_leftAffine`), proves it is Pappian when
`D` is a field (`Configuration.isPappian_leftAffine`, plus an incidence isomorphism with
`Configuration.AffinePlaneLine D`), and proves that geometric line addition and multiplication on
the `x`-axis `(0, 0)–(1, 0)` coincide with `D`'s `+` and `*` for every off-axis auxiliary point
`B₁`.

## Main declarations

- `Configuration.LeftAffineLine`, `Configuration.LeftAffineLine.mkDir`,
  `Configuration.instAffinePlaneLeftAffine`: left-affine coordinate plane
  `(D × D, LeftAffineLine D)` for any division ring `D`.
- `Configuration.isDesarguesian_leftAffine`, `Configuration.isPappian_leftAffine`,
  `Configuration.leftAffineIsoCoord`, `Configuration.isDesarguesian_coord`,
  `Configuration.isPappian_coord`: Desarguesianity over division rings and Pappianity /
  isomorphism with `Configuration.AffinePlaneLine` over fields.
- `Configuration.LeftAffineLine.xAxisPoint`, `Configuration.LeftAffineLine.xAxisEquiv`,
  `Configuration.LeftAffineLine.lineAdd_xAxis`, `Configuration.LeftAffineLine.lineMul_xAxis`,
  `Configuration.LeftAffineLine.isSkewFieldOps_xAxis`: identification of geometric line arithmetic
  with `(D, +, *)` independently of `B₁`.

## References

* Orgest Zaka, James F. Peters, *Advances in the Geometry of the Ratio of Linear Points in the
  Desargues Affine Plane Skew Field*, arXiv:2208.12745 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Configuration

section LeftAffineModel

/-- A left-affine line in `D × D` over a division ring `D`, given as a `Set (D × D)` of the form
`{p₀ + (t * v.1, t * v.2) | t : D}` with `v ≠ 0`. -/
@[ext]
structure LeftAffineLine (D : Type*) [DivisionRing D] where
  /-- Point set of the line in `D × D`. -/
  carrier : Set (D × D)
  /-- Witness `(p₀, v)` with `v ≠ 0` and `carrier = {p₀ + (t * v.1, t * v.2) | t : D}`. -/
  exists_param : ∃ p₀ v : D × D, v ≠ 0 ∧
    carrier = {p : D × D | ∃ t : D, p = (p₀.1 + t * v.1, p₀.2 + t * v.2)}

instance (D : Type*) [DivisionRing D] : SetLike (LeftAffineLine D) (D × D) where
  coe := LeftAffineLine.carrier
  coe_injective := fun _ _ h ↦ LeftAffineLine.ext h

/-- Membership in `LeftAffineLine D` reduces to membership in `carrier`. -/
@[grind =] lemma mem_leftAffineLine_iff {D : Type*} [DivisionRing D]
    {p : D × D} {l : LeftAffineLine D} : p ∈ l ↔ p ∈ l.carrier := by rfl

/-- Construct a `LeftAffineLine D` through `p₀` with nonzero direction `v`. -/
def LeftAffineLine.mkDir {D : Type*} [DivisionRing D] (p₀ v : D × D) (hv : v ≠ 0) :
    LeftAffineLine D where
  carrier := {p : D × D | ∃ t : D, p = (p₀.1 + t * v.1, p₀.2 + t * v.2)}
  exists_param := ⟨p₀, v, hv, rfl⟩

/-- Membership characterization for `Configuration.LeftAffineLine.mkDir`. -/
@[simp] lemma LeftAffineLine.mem_mkDir {D : Type*} [DivisionRing D]
    {p₀ v p : D × D} (hv : v ≠ 0) :
    p ∈ LeftAffineLine.mkDir p₀ v hv ↔ ∃ t : D, p = (p₀.1 + t * v.1, p₀.2 + t * v.2) := by
  unfold LeftAffineLine.mkDir; rfl

private lemma leftAffine_line_eq_of_mem {D : Type*} [DivisionRing D] {l : LeftAffineLine D}
    {p₁ p₂ : D × D} (hne : p₁ ≠ p₂) (h₁ : p₁ ∈ l) (h₂ : p₂ ∈ l) :
    l.carrier =
      {p : D × D | ∃ t : D, p = (p₁.1 + t * (p₂.1 - p₁.1), p₁.2 + t * (p₂.2 - p₁.2))} := by
  obtain ⟨q₀, v, hv, hl⟩ := l.exists_param
  change p₁ ∈ l.carrier at h₁
  change p₂ ∈ l.carrier at h₂
  rw [hl] at h₁ h₂ ⊢
  rcases h₁ with ⟨t₁, rfl⟩
  rcases h₂ with ⟨t₂, rfl⟩
  have ht : t₂ - t₁ ≠ 0 := by
    intro h0
    apply hne
    have : t₂ = t₁ := sub_eq_zero.mp h0
    subst this; rfl
  ext p; constructor
  · rintro ⟨s, rfl⟩
    refine ⟨(s - t₁) * (t₂ - t₁)⁻¹, Prod.ext ?_ ?_⟩
    · dsimp only
      have hdiff : q₀.1 + t₂ * v.1 - (q₀.1 + t₁ * v.1) = (t₂ - t₁) * v.1 := by noncomm_ring
      rw [hdiff, ← mul_assoc, mul_assoc (s - t₁), inv_mul_cancel₀ ht, mul_one]
      noncomm_ring
    · dsimp only
      have hdiff : q₀.2 + t₂ * v.2 - (q₀.2 + t₁ * v.2) = (t₂ - t₁) * v.2 := by noncomm_ring
      rw [hdiff, ← mul_assoc, mul_assoc (s - t₁), inv_mul_cancel₀ ht, mul_one]
      noncomm_ring
  · rintro ⟨s, rfl⟩
    refine ⟨t₁ + s * (t₂ - t₁), Prod.ext ?_ ?_⟩
    · dsimp only
      have hdiff : q₀.1 + t₂ * v.1 - (q₀.1 + t₁ * v.1) = (t₂ - t₁) * v.1 := by noncomm_ring
      rw [hdiff]; noncomm_ring
    · dsimp only
      have hdiff : q₀.2 + t₂ * v.2 - (q₀.2 + t₁ * v.2) = (t₂ - t₁) * v.2 := by noncomm_ring
      rw [hdiff]; noncomm_ring

private lemma leftAffine_parallel_iff_dir {D : Type*} [DivisionRing D]
    {p₁ p₂ v₁ v₂ : D × D} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    Parallel (D × D) (LeftAffineLine.mkDir p₁ v₁ hv₁) (LeftAffineLine.mkDir p₂ v₂ hv₂) ↔
      ∃ c : D, c ≠ 0 ∧ v₂ = (c * v₁.1, c * v₁.2) := by
  constructor
  · intro hpar
    rcases hpar with heq | hdisj
    · have h0 : p₂ ∈ LeftAffineLine.mkDir p₁ v₁ hv₁ := by rw [heq]; exact ⟨0, by simp⟩
      have h1 : (p₂.1 + v₂.1, p₂.2 + v₂.2) ∈ LeftAffineLine.mkDir p₁ v₁ hv₁ := by
        rw [heq]; exact ⟨1, by simp⟩
      rcases h0 with ⟨t₀, ht₀⟩
      rcases h1 with ⟨t₁, ht₁⟩
      have hv_eq : v₂ = ((t₁ - t₀) * v₁.1, (t₁ - t₀) * v₁.2) := by
        have h1x := congrArg Prod.fst ht₁
        have h0x := congrArg Prod.fst ht₀
        have h1y := congrArg Prod.snd ht₁
        have h0y := congrArg Prod.snd ht₀
        dsimp at h1x h0x h1y h0y
        exact Prod.ext
          (calc v₂.1 = (p₂.1 + v₂.1) - p₂.1 := by noncomm_ring
            _ = (p₁.1 + t₁ * v₁.1) - (p₁.1 + t₀ * v₁.1) := by rw [h1x, h0x]
            _ = (t₁ - t₀) * v₁.1 := by noncomm_ring)
          (calc v₂.2 = (p₂.2 + v₂.2) - p₂.2 := by noncomm_ring
            _ = (p₁.2 + t₁ * v₁.2) - (p₁.2 + t₀ * v₁.2) := by rw [h1y, h0y]
            _ = (t₁ - t₀) * v₁.2 := by noncomm_ring)
      refine ⟨t₁ - t₀, ?_, hv_eq⟩
      intro h0; apply hv₂; rw [hv_eq, h0]; simp
    · by_contra hnc
      have hsolve : ∃ t s : D,
          (p₁.1 + t * v₁.1, p₁.2 + t * v₁.2) = (p₂.1 + s * v₂.1, p₂.2 + s * v₂.2) := by
        by_cases hv₁0 : v₁.1 = 0
        · have hv₁2 : v₁.2 ≠ 0 := fun h ↦ hv₁ (Prod.ext hv₁0 h)
          have hv₂0 : v₂.1 ≠ 0 := fun h ↦ hnc
            ⟨v₂.2 * v₁.2⁻¹, fun hc ↦ hv₂ (Prod.ext h (by
              calc v₂.2 = (v₂.2 * v₁.2⁻¹) * v₁.2 := by rw [mul_assoc, inv_mul_cancel₀ hv₁2, mul_one]
                _ = 0 * v₁.2 := by rw [hc]
                _ = 0 := zero_mul _)),
              Prod.ext (by simp [hv₁0, h])
                (by dsimp only; rw [mul_assoc, inv_mul_cancel₀ hv₁2, mul_one])⟩
          set s := (p₁.1 - p₂.1) * v₂.1⁻¹
          set t := ((p₁.1 - p₂.1) * v₂.1⁻¹ * v₂.2 + p₂.2 - p₁.2) * v₁.2⁻¹
          refine ⟨t, s, Prod.ext ?_ ?_⟩
          · rw [hv₁0, mul_zero, add_zero]
            simp only [s]
            rw [mul_assoc, inv_mul_cancel₀ hv₂0, mul_one]; noncomm_ring
          · dsimp only [t, s]
            rw [mul_assoc _ v₁.2⁻¹ v₁.2, inv_mul_cancel₀ hv₁2, mul_one]; noncomm_ring
        · set Δ := v₂.2 - v₂.1 * v₁.1⁻¹ * v₁.2
          have hΔ : Δ ≠ 0 := by
            intro h0
            apply hnc
            have hv₂2 : v₂.2 = (v₂.1 * v₁.1⁻¹) * v₁.2 := sub_eq_zero.mp h0
            refine ⟨v₂.1 * v₁.1⁻¹, ?_,
              Prod.ext (by dsimp only; rw [mul_assoc, inv_mul_cancel₀ hv₁0, mul_one]) hv₂2⟩
            intro hc
            apply hv₂
            have hv₂1 : v₂.1 = 0 := by
              calc v₂.1 = (v₂.1 * v₁.1⁻¹) * v₁.1 := by rw [mul_assoc, inv_mul_cancel₀ hv₁0, mul_one]
                _ = 0 * v₁.1 := by rw [hc]
                _ = 0 := zero_mul _
            have hv₂2' : v₂.2 = 0 := by rw [hv₂2, hc, zero_mul]
            exact Prod.ext hv₂1 hv₂2'
          set d₁ := p₁.1 - p₂.1
          set d₂ := p₁.2 - p₂.2
          set s := (d₂ - d₁ * v₁.1⁻¹ * v₁.2) * Δ⁻¹
          set t := (s * v₂.1 - d₁) * v₁.1⁻¹
          refine ⟨t, s, Prod.ext ?_ ?_⟩
          · simp only [t, d₁]
            rw [mul_assoc, inv_mul_cancel₀ hv₁0, mul_one]; noncomm_ring
          · have hsΔ : s * Δ = d₂ - d₁ * v₁.1⁻¹ * v₁.2 := by
              rw [mul_assoc, inv_mul_cancel₀ hΔ, mul_one]
            calc p₁.2 + t * v₁.2
                = p₁.2 + s * v₂.2 - s * Δ - d₁ * v₁.1⁻¹ * v₁.2 := by
                    simp only [t, Δ]; noncomm_ring
              _ = p₂.2 + s * v₂.2 := by rw [hsΔ]; simp only [d₂]; noncomm_ring
      obtain ⟨t, s, hts⟩ := hsolve
      exact hdisj (p₁.1 + t * v₁.1, p₁.2 + t * v₁.2) ⟨⟨t, rfl⟩, ⟨s, hts⟩⟩
  · rintro ⟨c, hc, rfl⟩
    by_cases hmem : p₂ ∈ LeftAffineLine.mkDir p₁ v₁ hv₁
    · left; ext p; constructor
      · rintro ⟨t, rfl⟩
        rcases hmem with ⟨t₂, ht₂⟩
        refine ⟨(t - t₂) * c⁻¹, Prod.ext ?_ ?_⟩
        · dsimp only
          have h2x := congrArg Prod.fst ht₂; dsimp at h2x
          rw [h2x, ← mul_assoc, mul_assoc (t - t₂), inv_mul_cancel₀ hc, mul_one]; noncomm_ring
        · dsimp only
          have h2y := congrArg Prod.snd ht₂; dsimp at h2y
          rw [h2y, ← mul_assoc, mul_assoc (t - t₂), inv_mul_cancel₀ hc, mul_one]; noncomm_ring
      · rintro ⟨s, rfl⟩
        rcases hmem with ⟨t₂, ht₂⟩
        refine ⟨t₂ + s * c, Prod.ext ?_ ?_⟩
        · dsimp only
          have h2x := congrArg Prod.fst ht₂; dsimp at h2x; rw [h2x]; noncomm_ring
        · dsimp only
          have h2y := congrArg Prod.snd ht₂; dsimp at h2y; rw [h2y]; noncomm_ring
    · right; intro p ⟨⟨t, hp₁⟩, ⟨s, hp₂⟩⟩
      apply hmem
      refine ⟨t - s * c, Prod.ext ?_ ?_⟩
      · have hx := (congrArg Prod.fst hp₁).symm.trans (congrArg Prod.fst hp₂)
        dsimp at hx
        calc p₂.1 = p₂.1 + s * (c * v₁.1) - s * c * v₁.1 := by noncomm_ring
          _ = p₁.1 + t * v₁.1 - s * c * v₁.1 := by rw [← hx]
          _ = p₁.1 + (t - s * c) * v₁.1 := by noncomm_ring
      · have hy := (congrArg Prod.snd hp₁).symm.trans (congrArg Prod.snd hp₂)
        dsimp at hy
        calc p₂.2 = p₂.2 + s * (c * v₁.2) - s * c * v₁.2 := by noncomm_ring
          _ = p₁.2 + t * v₁.2 - s * c * v₁.2 := by rw [← hy]
          _ = p₁.2 + (t - s * c) * v₁.2 := by noncomm_ring

/-- Over any division ring `D`, `(D × D, LeftAffineLine D)` is a combinatorial affine plane. -/
instance instAffinePlaneLeftAffine (D : Type*) [DivisionRing D] :
    AffinePlane (D × D) (LeftAffineLine D) := by
  refine AffinePlane.of_playfair (P := D × D) (L := LeftAffineLine D) ?_ ?_ ?_
  · intro p₁ p₂ hne
    have hv : (p₂.1 - p₁.1, p₂.2 - p₁.2) ≠ 0 := by
      intro h; apply hne; ext <;> [exact (sub_eq_zero.mp (congrArg Prod.fst h)).symm;
        exact (sub_eq_zero.mp (congrArg Prod.snd h)).symm]
    refine ⟨LeftAffineLine.mkDir p₁ (p₂.1 - p₁.1, p₂.2 - p₁.2) hv,
      ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩, fun m ⟨hm₁, hm₂⟩ ↦ ?_⟩
    exact SetLike.coe_injective (leftAffine_line_eq_of_mem hne hm₁ hm₂)
  · intro l p hpl
    obtain ⟨q₀, v, hv, hl⟩ := l.exists_param
    have hl_eq : l = LeftAffineLine.mkDir q₀ v hv := SetLike.coe_injective hl
    subst hl_eq
    refine ⟨LeftAffineLine.mkDir p v hv, ⟨⟨0, by simp⟩, ?_⟩, fun m ⟨hpm, hdisj⟩ ↦ ?_⟩
    · intro q ⟨hqm, hql⟩
      have hpar : Parallel (D × D) (LeftAffineLine.mkDir q₀ v hv)
          (LeftAffineLine.mkDir p v hv) :=
        (leftAffine_parallel_iff_dir hv hv).mpr ⟨1, one_ne_zero, by simp⟩
      rcases hpar with heq | hdisj'
      · exact hpl (heq ▸ ⟨0, by simp⟩)
      · exact hdisj' q ⟨hql, hqm⟩
    · obtain ⟨r₀, w, hw, hm⟩ := m.exists_param
      have hm_eq : m = LeftAffineLine.mkDir r₀ w hw := SetLike.coe_injective hm
      subst hm_eq
      have hpar : Parallel (D × D) (LeftAffineLine.mkDir q₀ v hv)
          (LeftAffineLine.mkDir r₀ w hw) :=
        Or.inr fun q ⟨hq₁, hq₂⟩ ↦ hdisj q ⟨hq₂, hq₁⟩
      obtain ⟨c, hc, hvw⟩ := (leftAffine_parallel_iff_dir hv hw).mp hpar
      have hm' : LeftAffineLine.mkDir r₀ w hw = LeftAffineLine.mkDir p w hw := by
        ext x; constructor
        · rintro ⟨s, rfl⟩
          rcases hpm with ⟨s₀, hs₀⟩
          refine ⟨s - s₀, Prod.ext ?_ ?_⟩
          · have hx := congrArg Prod.fst hs₀; dsimp at hx; rw [hx]; noncomm_ring
          · have hy := congrArg Prod.snd hs₀; dsimp at hy; rw [hy]; noncomm_ring
        · rintro ⟨s, rfl⟩
          rcases hpm with ⟨s₀, hs₀⟩
          refine ⟨s₀ + s, Prod.ext ?_ ?_⟩
          · have hx := congrArg Prod.fst hs₀; dsimp at hx; rw [hx]; noncomm_ring
          · have hy := congrArg Prod.snd hs₀; dsimp at hy; rw [hy]; noncomm_ring
      rw [hm']
      ext x; constructor
      · rintro ⟨s, rfl⟩
        refine ⟨s * c, ?_⟩
        rw [hvw]; dsimp; rw [mul_assoc, mul_assoc]
      · rintro ⟨t, rfl⟩
        refine ⟨t * c⁻¹, ?_⟩
        rw [hvw]; dsimp; rw [← mul_assoc, mul_assoc t, inv_mul_cancel₀ hc, mul_one]
        rw [← mul_assoc, mul_assoc t, inv_mul_cancel₀ hc, mul_one]
  · refine ⟨(0, 0), (1, 0), (0, 1), by simp, by simp, by simp, ?_⟩
    rintro ⟨l, h1, h2, h3⟩
    have hv : ((1 : D), (0 : D)) ≠ 0 := by simp
    have hne01 : ((0 : D), (0 : D)) ≠ ((1 : D), (0 : D)) := by simp
    have hl : l = LeftAffineLine.mkDir (0, 0) (1, 0) hv := by
      apply SetLike.coe_injective
      change l.carrier = _
      rw [leftAffine_line_eq_of_mem hne01 h1 h2]
      ext p; simp [LeftAffineLine.mkDir, mem_leftAffineLine_iff]
    rw [hl] at h3
    rcases h3 with ⟨t, ht⟩
    have := congrArg Prod.snd ht
    simp at this

private lemma leftAffine_parallel_vec_iff {D : Type*} [DivisionRing D] {l₁ l₂ : LeftAffineLine D}
    {a₁ b₁ a₂ b₂ : D × D} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂)
    (ha₁ : a₁ ∈ l₁) (hb₁ : b₁ ∈ l₁) (ha₂ : a₂ ∈ l₂) (hb₂ : b₂ ∈ l₂) :
    Parallel (D × D) l₁ l₂ ↔
      ∃ c : D, c ≠ 0 ∧ (b₂.1 - a₂.1, b₂.2 - a₂.2) = (c * (b₁.1 - a₁.1), c * (b₁.2 - a₁.2)) := by
  have hv₁ : (b₁.1 - a₁.1, b₁.2 - a₁.2) ≠ 0 := fun h ↦ h₁ (Prod.ext
    (sub_eq_zero.mp (congrArg Prod.fst h)).symm (sub_eq_zero.mp (congrArg Prod.snd h)).symm)
  have hv₂ : (b₂.1 - a₂.1, b₂.2 - a₂.2) ≠ 0 := fun h ↦ h₂ (Prod.ext
    (sub_eq_zero.mp (congrArg Prod.fst h)).symm (sub_eq_zero.mp (congrArg Prod.snd h)).symm)
  have hl₁ : l₁ = LeftAffineLine.mkDir a₁ (b₁.1 - a₁.1, b₁.2 - a₁.2) hv₁ :=
    SetLike.coe_injective (leftAffine_line_eq_of_mem h₁ ha₁ hb₁)
  have hl₂ : l₂ = LeftAffineLine.mkDir a₂ (b₂.1 - a₂.1, b₂.2 - a₂.2) hv₂ :=
    SetLike.coe_injective (leftAffine_line_eq_of_mem h₂ ha₂ hb₂)
  rw [hl₁, hl₂]
  exact leftAffine_parallel_iff_dir hv₁ hv₂

private lemma leftAffine_mem_param_of_ne {D : Type*} [DivisionRing D] {l : LeftAffineLine D}
    {a b x : D × D} (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) (hx : x ∈ l) :
    ∃ t : D, x = (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2)) := by
  have hx' : x ∈ l.carrier := hx
  rw [leftAffine_line_eq_of_mem hab ha hb] at hx'
  exact hx'

private lemma leftAffine_linindep_cancel {D : Type*} [DivisionRing D] {u v : D × D}
    (hv : v ≠ 0) (hind : ¬ ∃ c : D, u = (c * v.1, c * v.2)) {α β : D}
    (heq : (α * u.1, α * u.2) = (β * v.1, β * v.2)) : α = 0 ∧ β = 0 := by
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  dsimp at h1 h2
  have hα : α = 0 := by
    by_contra h
    apply hind
    refine ⟨α⁻¹ * β, Prod.ext ?_ ?_⟩
    · calc u.1 = α⁻¹ * (α * u.1) := by rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]
        _ = α⁻¹ * (β * v.1) := by rw [h1]
        _ = (α⁻¹ * β) * v.1 := (mul_assoc _ _ _).symm
    · calc u.2 = α⁻¹ * (α * u.2) := by rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]
        _ = α⁻¹ * (β * v.2) := by rw [h2]
        _ = (α⁻¹ * β) * v.2 := (mul_assoc _ _ _).symm
  refine ⟨hα, ?_⟩
  rw [hα, zero_mul] at h1 h2
  by_contra hβ
  apply hv
  ext
  · exact (mul_eq_zero.mp h1.symm).resolve_left hβ
  · exact (mul_eq_zero.mp h2.symm).resolve_left hβ

/-- Over any division ring `D`, `(D × D, LeftAffineLine D)` satisfies Desargues' axiom. -/
instance isDesarguesian_leftAffine (D : Type*) [DivisionRing D] :
    IsDesarguesian (D × D) (LeftAffineLine D) := by
  classical
  refine ⟨fun {A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C'} hcfg ↦ ?_⟩
  rw [isDesarguesConfig_def] at hcfg
  rcases hcfg with ⟨⟨hAA, hAA'⟩, ⟨hBB, hBB'⟩, ⟨hCC, hCC'⟩, ⟨hAB_A, hAB_B⟩, ⟨hA'B'_A', hA'B'_B'⟩,
    ⟨hBC_B, hBC_C⟩, ⟨hB'C'_B', hB'C'_C'⟩, ⟨hAC_A, hAC_C⟩, ⟨hA'C'_A', hA'C'_C'⟩,
    hAC_ne, hA'C'_ne, hlAB_ne, hlBC_ne, hpw, hparAB, hparBC, hpersp⟩
  have h12 : lAA' ≠ lBB' := (List.pairwise_cons.mp hpw).1 _ (by simp)
  have h13 : lAA' ≠ lCC' := (List.pairwise_cons.mp hpw).1 _ (by simp)
  have h23 : lBB' ≠ lCC' :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 _ (by simp)
  have hAA'_ne : A ≠ A' := by
    rintro rfl; exact hlAB_ne (hparAB.eq_of_mem hAB_A hA'B'_A')
  have hBB'_ne : B ≠ B' := by
    rintro rfl; exact hlAB_ne (hparAB.eq_of_mem hAB_B hA'B'_B')
  have hCC'_ne : C ≠ C' := by
    rintro rfl; exact hlBC_ne (hparBC.eq_of_mem hBC_C hB'C'_C')
  have hAB_ne : A ≠ B := by
    rintro rfl
    rcases hpersp with ⟨hp12, _⟩ | ⟨p₀, hpA, hpB, hpC⟩
    · exact h12 (hp12.eq_of_mem hAA hBB)
    · have hp₀ : A = p₀ := PartialLinear.eq_of_ne_line h12 hAA hpA hBB hpB
      subst hp₀
      have hlBC_eq : lBC = lCC' := PartialLinear.eq_of_ne_point hAC_ne hBC_B hBC_C hpC hCC
      have hlB'C'_eq : lB'C' = lCC' :=
        (hparBC.symm.eq_of_mem hB'C'_C' (hlBC_eq ▸ hCC')).trans hlBC_eq
      have hB'p : B' = A :=
        PartialLinear.eq_of_ne_line h23 hBB' hpB (hlB'C'_eq ▸ hB'C'_B') hpC
      exact hBB'_ne hB'p.symm
  have hBC_ne : B ≠ C := by
    rintro rfl
    rcases hpersp with ⟨_, hp23⟩ | ⟨p₀, hpA, hpB, hpC⟩
    · exact h23 (hp23.eq_of_mem hBB hCC)
    · have hp₀ : B = p₀ := PartialLinear.eq_of_ne_line h23 hBB hpB hCC hpC
      subst hp₀
      have hlAB_eq : lAB = lAA' := PartialLinear.eq_of_ne_point hAC_ne hAB_A hAB_B hAA hpA
      have hlA'B'_eq : lA'B' = lAA' :=
        (hparAB.symm.eq_of_mem hA'B'_A' (hlAB_eq ▸ hAA')).trans hlAB_eq
      have hB'p : B' = B :=
        PartialLinear.eq_of_ne_line h12 (hlA'B'_eq ▸ hA'B'_B') hpA hBB' hpB
      exact hBB'_ne hB'p.symm
  have hA'B'_ne : A' ≠ B' := by
    rintro rfl
    rcases hpersp with ⟨hp12, _⟩ | ⟨p₀, hpA, hpB, hpC⟩
    · exact h12 (hp12.eq_of_mem hAA' hBB')
    · have hp₀ : A' = p₀ := PartialLinear.eq_of_ne_line h12 hAA' hpA hBB' hpB
      subst hp₀
      have hlB'C'_eq : lB'C' = lCC' :=
        PartialLinear.eq_of_ne_point hA'C'_ne hB'C'_B' hB'C'_C' hpC hCC'
      have hlBC_eq : lBC = lCC' :=
        (hparBC.eq_of_mem hBC_C (hlB'C'_eq.symm ▸ hCC)).trans hlB'C'_eq
      have hBp : B = A' := PartialLinear.eq_of_ne_line h23 hBB hpB (hlBC_eq ▸ hBC_B) hpC
      exact hBB'_ne hBp
  have hB'C'_ne : B' ≠ C' := by
    rintro rfl
    rcases hpersp with ⟨_, hp23⟩ | ⟨p₀, hpA, hpB, hpC⟩
    · exact h23 (hp23.eq_of_mem hBB' hCC')
    · have hp₀ : B' = p₀ := PartialLinear.eq_of_ne_line h23 hBB' hpB hCC' hpC
      subst hp₀
      have hlA'B'_eq : lA'B' = lAA' :=
        PartialLinear.eq_of_ne_point hA'C'_ne hA'B'_A' hA'B'_B' hAA' hpA
      have hlAB_eq : lAB = lAA' :=
        (hparAB.eq_of_mem hAB_A (hlA'B'_eq.symm ▸ hAA)).trans hlA'B'_eq
      have hBp : B = B' := PartialLinear.eq_of_ne_line h12 (hlAB_eq ▸ hAB_B) hpA hBB hpB
      exact hBB'_ne hBp
  rw [leftAffine_parallel_vec_iff hAC_ne hA'C'_ne hAC_A hAC_C hA'C'_A' hA'C'_C']
  rcases hpersp with ⟨hp12, hp23⟩ | ⟨p₀, hpA, hpB, hpC⟩
  · obtain ⟨β, hβ, hB_dir⟩ :=
      (leftAffine_parallel_vec_iff hAA'_ne hBB'_ne hAA hAA' hBB hBB').mp hp12
    obtain ⟨γ, hγ, hC_dir⟩ :=
      (leftAffine_parallel_vec_iff hAA'_ne hCC'_ne hAA hAA' hCC hCC').mp (hp12.trans hp23)
    obtain ⟨μ, hμ, hAB_dir⟩ :=
      (leftAffine_parallel_vec_iff hAB_ne hA'B'_ne hAB_A hAB_B hA'B'_A' hA'B'_B').mp hparAB
    obtain ⟨ν, hν, hBC_dir⟩ :=
      (leftAffine_parallel_vec_iff hBC_ne hB'C'_ne hBC_B hBC_C hB'C'_B' hB'C'_C').mp hparBC
    have hAB_ind : ¬ ∃ c : D, (A'.1 - A.1, A'.2 - A.2) =
        (c * (B.1 - A.1), c * (B.2 - A.2)) := by
      rintro ⟨c, hc⟩
      have hA'mem : A' ∈ lAB := by
        have hvAB : (B.1 - A.1, B.2 - A.2) ≠ 0 := fun h ↦ hAB_ne (Prod.ext
          (sub_eq_zero.mp (congrArg Prod.fst h)).symm (sub_eq_zero.mp (congrArg Prod.snd h)).symm)
        have hl : lAB = LeftAffineLine.mkDir A (B.1 - A.1, B.2 - A.2) hvAB :=
          SetLike.coe_injective (leftAffine_line_eq_of_mem hAB_ne hAB_A hAB_B)
        rw [hl]; refine ⟨c, Prod.ext ?_ ?_⟩
        · have hx := congrArg Prod.fst hc; dsimp at hx; rw [← hx]; noncomm_ring
        · have hy := congrArg Prod.snd hc; dsimp at hy; rw [← hy]; noncomm_ring
      have hl_eq : lAA' = lAB := PartialLinear.eq_of_ne_point hAA'_ne hAA hAA' hAB_A hA'mem
      exact h12 (hp12.eq_of_mem (hl_eq ▸ hAB_B) hBB)
    have hBC_ind : ¬ ∃ c : D, (A'.1 - A.1, A'.2 - A.2) =
        (c * (C.1 - B.1), c * (C.2 - B.2)) := by
      rintro ⟨c, hc⟩
      have hB'mem : B' ∈ lBC := by
        have hvBC : (C.1 - B.1, C.2 - B.2) ≠ 0 := fun h ↦ hBC_ne (Prod.ext
          (sub_eq_zero.mp (congrArg Prod.fst h)).symm (sub_eq_zero.mp (congrArg Prod.snd h)).symm)
        have hl : lBC = LeftAffineLine.mkDir B (C.1 - B.1, C.2 - B.2) hvBC :=
          SetLike.coe_injective (leftAffine_line_eq_of_mem hBC_ne hBC_B hBC_C)
        rw [hl]; refine ⟨β * c, Prod.ext ?_ ?_⟩
        · have h1 := congrArg Prod.fst hB_dir; have h2 := congrArg Prod.fst hc
          dsimp at h1 h2 ⊢; rw [mul_assoc, ← h2, ← h1]; noncomm_ring
        · have h1 := congrArg Prod.snd hB_dir; have h2 := congrArg Prod.snd hc
          dsimp at h1 h2 ⊢; rw [mul_assoc, ← h2, ← h1]; noncomm_ring
      have hl_eq : lBB' = lBC := PartialLinear.eq_of_ne_point hBB'_ne hBB hBB' hBC_B hB'mem
      exact h23 (hp23.eq_of_mem (hl_eq ▸ hBC_C) hCC)
    have hBA_nz : (B.1 - A.1, B.2 - A.2) ≠ 0 := fun h ↦ hAB_ne (Prod.ext
      (sub_eq_zero.mp (congrArg Prod.fst h)).symm (sub_eq_zero.mp (congrArg Prod.snd h)).symm)
    have hCB_nz : (C.1 - B.1, C.2 - B.2) ≠ 0 := fun h ↦ hBC_ne (Prod.ext
      (sub_eq_zero.mp (congrArg Prod.fst h)).symm (sub_eq_zero.mp (congrArg Prod.snd h)).symm)
    have hAB_rel : ((β - 1) * (A'.1 - A.1), (β - 1) * (A'.2 - A.2)) =
        ((μ - 1) * (B.1 - A.1), (μ - 1) * (B.2 - A.2)) := by
      have h1 := congrArg Prod.fst hB_dir; have h2 := congrArg Prod.fst hAB_dir
      have h1' := congrArg Prod.snd hB_dir; have h2' := congrArg Prod.snd hAB_dir
      dsimp at h1 h2 h1' h2'
      refine Prod.ext ?_ ?_
      · calc (β - 1) * (A'.1 - A.1)
            = (B'.1 - B.1) - (A'.1 - A.1) := by rw [sub_mul, one_mul, ← h1]
          _ = (B'.1 - A'.1) - (B.1 - A.1) := by noncomm_ring
          _ = (μ - 1) * (B.1 - A.1) := by rw [sub_mul, one_mul, ← h2]
      · calc (β - 1) * (A'.2 - A.2)
            = (B'.2 - B.2) - (A'.2 - A.2) := by rw [sub_mul, one_mul, ← h1']
          _ = (B'.2 - A'.2) - (B.2 - A.2) := by noncomm_ring
          _ = (μ - 1) * (B.2 - A.2) := by rw [sub_mul, one_mul, ← h2']
    have hβ1 : β = 1 := sub_eq_zero.mp (leftAffine_linindep_cancel hBA_nz hAB_ind hAB_rel).1
    have hBC_rel : ((γ - 1) * (A'.1 - A.1), (γ - 1) * (A'.2 - A.2)) =
        ((ν - 1) * (C.1 - B.1), (ν - 1) * (C.2 - B.2)) := by
      rw [hβ1, one_mul, one_mul] at hB_dir
      have h1 := congrArg Prod.fst hC_dir; have h2 := congrArg Prod.fst hBC_dir
      have h3 := congrArg Prod.fst hB_dir
      have h1' := congrArg Prod.snd hC_dir; have h2' := congrArg Prod.snd hBC_dir
      have h3' := congrArg Prod.snd hB_dir
      dsimp at h1 h2 h3 h1' h2' h3'
      refine Prod.ext ?_ ?_
      · calc (γ - 1) * (A'.1 - A.1)
            = (C'.1 - C.1) - (B'.1 - B.1) := by rw [sub_mul, one_mul, ← h1, h3]
          _ = (C'.1 - B'.1) - (C.1 - B.1) := by noncomm_ring
          _ = (ν - 1) * (C.1 - B.1) := by rw [sub_mul, one_mul, ← h2]
      · calc (γ - 1) * (A'.2 - A.2)
            = (C'.2 - C.2) - (B'.2 - B.2) := by rw [sub_mul, one_mul, ← h1', h3']
          _ = (C'.2 - B'.2) - (C.2 - B.2) := by noncomm_ring
          _ = (ν - 1) * (C.2 - B.2) := by rw [sub_mul, one_mul, ← h2']
    have hγ1 : γ = 1 := sub_eq_zero.mp (leftAffine_linindep_cancel hCB_nz hBC_ind hBC_rel).1
    refine ⟨1, one_ne_zero, Prod.ext ?_ ?_⟩
    · have h1 := congrArg Prod.fst hC_dir; dsimp at h1; rw [hγ1, one_mul] at h1
      calc C'.1 - A'.1 = (C'.1 - C.1) + C.1 - A'.1 := by noncomm_ring
        _ = (A'.1 - A.1) + C.1 - A'.1 := by rw [h1]
        _ = 1 * (C.1 - A.1) := by noncomm_ring
    · have h1 := congrArg Prod.snd hC_dir; dsimp at h1; rw [hγ1, one_mul] at h1
      calc C'.2 - A'.2 = (C'.2 - C.2) + C.2 - A'.2 := by noncomm_ring
        _ = (A'.2 - A.2) + C.2 - A'.2 := by rw [h1]
        _ = 1 * (C.2 - A.2) := by noncomm_ring
  · have hpA_ne : p₀ ≠ A := by
      rintro rfl
      have hlAB_eq : lAB = lBB' := PartialLinear.eq_of_ne_point hAB_ne hAB_A hAB_B hpB hBB
      have hlA'B'_eq : lA'B' = lBB' :=
        (hparAB.symm.eq_of_mem hA'B'_B' (hlAB_eq ▸ hBB')).trans hlAB_eq
      exact hAA'_ne (PartialLinear.eq_of_ne_line h12 hpA hAA' hpB (hlA'B'_eq ▸ hA'B'_A'))
    have hpB_ne : p₀ ≠ B := by
      rintro rfl
      have hlAB_eq : lAB = lAA' := PartialLinear.eq_of_ne_point hAB_ne hAB_A hAB_B hAA hpA
      have hlA'B'_eq : lA'B' = lAA' :=
        (hparAB.symm.eq_of_mem hA'B'_A' (hlAB_eq ▸ hAA')).trans hlAB_eq
      exact hBB'_ne (PartialLinear.eq_of_ne_line h12 hpA (hlA'B'_eq ▸ hA'B'_B') hpB hBB')
    have hpC_ne : p₀ ≠ C := by
      rintro rfl
      have hlBC_eq : lBC = lBB' := PartialLinear.eq_of_ne_point hBC_ne hBC_B hBC_C hBB hpB
      have hlB'C'_eq : lB'C' = lBB' :=
        (hparBC.symm.eq_of_mem hB'C'_B' (hlBC_eq ▸ hBB')).trans hlBC_eq
      exact hCC'_ne (PartialLinear.eq_of_ne_line h23 hpB (hlB'C'_eq ▸ hB'C'_C') hpC hCC')
    obtain ⟨α, hα_eq⟩ := leftAffine_mem_param_of_ne hpA_ne hpA hAA hAA'
    obtain ⟨β, hβ_eq⟩ := leftAffine_mem_param_of_ne hpB_ne hpB hBB hBB'
    obtain ⟨γ, hγ_eq⟩ := leftAffine_mem_param_of_ne hpC_ne hpC hCC hCC'
    obtain ⟨μ, hμ, hAB_dir⟩ :=
      (leftAffine_parallel_vec_iff hAB_ne hA'B'_ne hAB_A hAB_B hA'B'_A' hA'B'_B').mp hparAB
    obtain ⟨ν, hν, hBC_dir⟩ :=
      (leftAffine_parallel_vec_iff hBC_ne hB'C'_ne hBC_B hBC_C hB'C'_B' hB'C'_C').mp hparBC
    have hBp_nz : (B.1 - p₀.1, B.2 - p₀.2) ≠ 0 := fun h ↦ hpB_ne (Prod.ext
      (sub_eq_zero.mp (congrArg Prod.fst h)).symm (sub_eq_zero.mp (congrArg Prod.snd h)).symm)
    have hAB_ind : ¬ ∃ c : D, (A.1 - p₀.1, A.2 - p₀.2) =
        (c * (B.1 - p₀.1), c * (B.2 - p₀.2)) := by
      rintro ⟨c, hc⟩
      have hAmem : A ∈ lBB' := by
        have hl : lBB' = LeftAffineLine.mkDir p₀ (B.1 - p₀.1, B.2 - p₀.2) hBp_nz :=
          SetLike.coe_injective (leftAffine_line_eq_of_mem hpB_ne hpB hBB)
        rw [hl]; refine ⟨c, Prod.ext ?_ ?_⟩
        · have hx := congrArg Prod.fst hc; dsimp at hx; rw [← hx]; noncomm_ring
        · have hy := congrArg Prod.snd hc; dsimp at hy; rw [← hy]; noncomm_ring
      exact h12 (PartialLinear.eq_of_ne_point hpA_ne hpA hAA hpB hAmem)
    have hCB_ind : ¬ ∃ c : D, (C.1 - p₀.1, C.2 - p₀.2) =
        (c * (B.1 - p₀.1), c * (B.2 - p₀.2)) := by
      rintro ⟨c, hc⟩
      have hCmem : C ∈ lBB' := by
        have hl : lBB' = LeftAffineLine.mkDir p₀ (B.1 - p₀.1, B.2 - p₀.2) hBp_nz :=
          SetLike.coe_injective (leftAffine_line_eq_of_mem hpB_ne hpB hBB)
        rw [hl]; refine ⟨c, Prod.ext ?_ ?_⟩
        · have hx := congrArg Prod.fst hc; dsimp at hx; rw [← hx]; noncomm_ring
        · have hy := congrArg Prod.snd hc; dsimp at hy; rw [← hy]; noncomm_ring
      exact h23 (PartialLinear.eq_of_ne_point hpC_ne hpC hCC hpB hCmem).symm
    have hAB_rel : ((α - μ) * (A.1 - p₀.1), (α - μ) * (A.2 - p₀.2)) =
        ((β - μ) * (B.1 - p₀.1), (β - μ) * (B.2 - p₀.2)) := by
      have h1 := congrArg Prod.fst hα_eq; have h2 := congrArg Prod.fst hβ_eq
      have h3 := congrArg Prod.fst hAB_dir
      have h1' := congrArg Prod.snd hα_eq; have h2' := congrArg Prod.snd hβ_eq
      have h3' := congrArg Prod.snd hAB_dir
      dsimp at h1 h2 h3 h1' h2' h3'
      refine Prod.ext ?_ ?_
      · have h3d : B'.1 - A'.1 = μ * (B.1 - p₀.1) - μ * (A.1 - p₀.1) := by
          rw [h3, show B.1 - A.1 = (B.1 - p₀.1) - (A.1 - p₀.1) from by noncomm_ring, mul_sub]
        calc (α - μ) * (A.1 - p₀.1)
            = A'.1 - p₀.1 - μ * (A.1 - p₀.1) := by rw [h1]; noncomm_ring
          _ = (B'.1 - p₀.1) - (B'.1 - A'.1) - μ * (A.1 - p₀.1) := by noncomm_ring
          _ = (B'.1 - p₀.1) - (μ * (B.1 - p₀.1) - μ * (A.1 - p₀.1)) -
                μ * (A.1 - p₀.1) := by rw [h3d]
          _ = (β - μ) * (B.1 - p₀.1) := by rw [h2]; noncomm_ring
      · have h3d : B'.2 - A'.2 = μ * (B.2 - p₀.2) - μ * (A.2 - p₀.2) := by
          rw [h3', show B.2 - A.2 = (B.2 - p₀.2) - (A.2 - p₀.2) from by noncomm_ring, mul_sub]
        calc (α - μ) * (A.2 - p₀.2)
            = A'.2 - p₀.2 - μ * (A.2 - p₀.2) := by rw [h1']; noncomm_ring
          _ = (B'.2 - p₀.2) - (B'.2 - A'.2) - μ * (A.2 - p₀.2) := by noncomm_ring
          _ = (B'.2 - p₀.2) - (μ * (B.2 - p₀.2) - μ * (A.2 - p₀.2)) -
                μ * (A.2 - p₀.2) := by rw [h3d]
          _ = (β - μ) * (B.2 - p₀.2) := by rw [h2']; noncomm_ring
    have hαμ : α = μ := sub_eq_zero.mp (leftAffine_linindep_cancel hBp_nz hAB_ind hAB_rel).1
    have hβμ : β = μ := sub_eq_zero.mp (leftAffine_linindep_cancel hBp_nz hAB_ind hAB_rel).2
    have hCB_rel : ((γ - ν) * (C.1 - p₀.1), (γ - ν) * (C.2 - p₀.2)) =
        ((β - ν) * (B.1 - p₀.1), (β - ν) * (B.2 - p₀.2)) := by
      have h1 := congrArg Prod.fst hγ_eq; have h2 := congrArg Prod.fst hβ_eq
      have h3 := congrArg Prod.fst hBC_dir
      have h1' := congrArg Prod.snd hγ_eq; have h2' := congrArg Prod.snd hβ_eq
      have h3' := congrArg Prod.snd hBC_dir
      dsimp at h1 h2 h3 h1' h2' h3'
      refine Prod.ext ?_ ?_
      · have h3d : C'.1 - B'.1 = ν * (C.1 - p₀.1) - ν * (B.1 - p₀.1) := by
          rw [h3, show C.1 - B.1 = (C.1 - p₀.1) - (B.1 - p₀.1) from by noncomm_ring, mul_sub]
        calc (γ - ν) * (C.1 - p₀.1)
            = C'.1 - p₀.1 - ν * (C.1 - p₀.1) := by rw [h1]; noncomm_ring
          _ = (B'.1 - p₀.1) + (C'.1 - B'.1) - ν * (C.1 - p₀.1) := by noncomm_ring
          _ = (B'.1 - p₀.1) + (ν * (C.1 - p₀.1) - ν * (B.1 - p₀.1)) -
                ν * (C.1 - p₀.1) := by rw [h3d]
          _ = (β - ν) * (B.1 - p₀.1) := by rw [h2]; noncomm_ring
      · have h3d : C'.2 - B'.2 = ν * (C.2 - p₀.2) - ν * (B.2 - p₀.2) := by
          rw [h3', show C.2 - B.2 = (C.2 - p₀.2) - (B.2 - p₀.2) from by noncomm_ring, mul_sub]
        calc (γ - ν) * (C.2 - p₀.2)
            = C'.2 - p₀.2 - ν * (C.2 - p₀.2) := by rw [h1']; noncomm_ring
          _ = (B'.2 - p₀.2) + (C'.2 - B'.2) - ν * (C.2 - p₀.2) := by noncomm_ring
          _ = (B'.2 - p₀.2) + (ν * (C.2 - p₀.2) - ν * (B.2 - p₀.2)) -
                ν * (C.2 - p₀.2) := by rw [h3d]
          _ = (β - ν) * (B.2 - p₀.2) := by rw [h2']; noncomm_ring
    have hγν : γ = ν := sub_eq_zero.mp (leftAffine_linindep_cancel hBp_nz hCB_ind hCB_rel).1
    have hβν : β = ν := sub_eq_zero.mp (leftAffine_linindep_cancel hBp_nz hCB_ind hCB_rel).2
    have hγα : γ = α := hγν.trans (hβν.symm.trans (hβμ.trans hαμ.symm))
    refine ⟨α, hαμ ▸ hμ, Prod.ext ?_ ?_⟩
    · have h1 := congrArg Prod.fst hα_eq; have h2 := congrArg Prod.fst hγ_eq
      dsimp at h1 h2; rw [h1, h2, hγα]
      have hd : C.1 - A.1 = (C.1 - p₀.1) - (A.1 - p₀.1) := by noncomm_ring
      rw [hd, mul_sub]; noncomm_ring
    · have h1 := congrArg Prod.snd hα_eq; have h2 := congrArg Prod.snd hγ_eq
      dsimp at h1 h2; rw [h1, h2, hγα]
      have hd : C.2 - A.2 = (C.2 - p₀.2) - (A.2 - p₀.2) := by noncomm_ring
      rw [hd, mul_sub]; noncomm_ring

private lemma leftAffine_coord_unique {K : Type*} [Field K] {u v : K × K}
    (hv : v ≠ 0) (hind : ¬ ∃ c : K, u = (c * v.1, c * v.2))
    {a₁ b₁ a₂ b₂ : K}
    (h : (a₁ * u.1 + b₁ * v.1, a₁ * u.2 + b₁ * v.2) =
      (a₂ * u.1 + b₂ * v.1, a₂ * u.2 + b₂ * v.2)) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  dsimp at h1 h2
  have heq : ((a₁ - a₂) * u.1, (a₁ - a₂) * u.2) =
      ((b₂ - b₁) * v.1, (b₂ - b₁) * v.2) :=
    Prod.ext (by linear_combination h1) (by linear_combination h2)
  obtain ⟨ha, hb⟩ := leftAffine_linindep_cancel hv hind heq
  exact ⟨sub_eq_zero.mp ha, (sub_eq_zero.mp hb).symm⟩

/-- Over any field `K`, `(K × K, LeftAffineLine K)` satisfies Pappus's axiom. -/
instance isPappian_leftAffine (K : Type*) [Field K] :
    IsPappian (K × K) (LeftAffineLine K) := by
  classical
  refine ⟨fun {l₁ l₂ A B C A' B' C' lAB' lA'B lBC' lB'C lAC' lA'C} hl12
    hAl1 hBl1 hCl1 hAl2 hBl2 hCl2 hA'l2 hB'l2 hC'l2 hA'l1 hB'l1 hC'l1
    hAB hBC hAC hA'B' hB'C' hA'C' ⟨hAB'_A, hAB'_B'⟩ ⟨hA'B_A', hA'B_B⟩
    ⟨hBC'_B, hBC'_C'⟩ ⟨hB'C_B', hB'C_C⟩ ⟨hAC'_A, hAC'_C'⟩ ⟨hA'C_A', hA'C_C⟩
    hpar1 hpar2 ↦ ?_⟩
  have hAB'_ne : A ≠ B' := fun e ↦ hAl2 (e ▸ hB'l2)
  have hA'B_ne : A' ≠ B := fun e ↦ hBl2 (e ▸ hA'l2)
  have hBC'_ne : B ≠ C' := fun e ↦ hBl2 (e ▸ hC'l2)
  have hB'C_ne : B' ≠ C := fun e ↦ hCl2 (e ▸ hB'l2)
  have hAC'_ne : A ≠ C' := fun e ↦ hAl2 (e ▸ hC'l2)
  have hA'C_ne : A' ≠ C := fun e ↦ hCl2 (e ▸ hA'l2)
  rw [leftAffine_parallel_vec_iff hAC'_ne hA'C_ne hAC'_A hAC'_C' hA'C_A' hA'C_C]
  obtain ⟨μ, hμ, hdir1⟩ :=
    (leftAffine_parallel_vec_iff hAB'_ne hA'B_ne hAB'_A hAB'_B' hA'B_A' hA'B_B).mp hpar1
  obtain ⟨ν, hν, hdir2⟩ :=
    (leftAffine_parallel_vec_iff hBC'_ne hB'C_ne hBC'_B hBC'_C' hB'C_B' hB'C_C).mp hpar2
  by_cases hpar12 : Parallel (K × K) l₁ l₂
  · have hv_nz : (B.1 - A.1, B.2 - A.2) ≠ 0 := fun h ↦ hAB (Prod.ext
      (sub_eq_zero.mp (congrArg Prod.fst h)).symm (sub_eq_zero.mp (congrArg Prod.snd h)).symm)
    have hind : ¬ ∃ c : K, (A'.1 - A.1, A'.2 - A.2) =
        (c * (B.1 - A.1), c * (B.2 - A.2)) := by
      rintro ⟨c, hc⟩
      have hl1 : l₁ = LeftAffineLine.mkDir A (B.1 - A.1, B.2 - A.2) hv_nz :=
        SetLike.coe_injective (leftAffine_line_eq_of_mem hAB hAl1 hBl1)
      apply hA'l1; rw [hl1]; refine ⟨c, Prod.ext ?_ ?_⟩
      · have hx := congrArg Prod.fst hc; dsimp at hx; linear_combination hx
      · have hy := congrArg Prod.snd hc; dsimp at hy; linear_combination hy
    obtain ⟨c, hc_eq⟩ := leftAffine_mem_param_of_ne hAB hAl1 hBl1 hCl1
    obtain ⟨t, ht, ht_eq⟩ := (leftAffine_parallel_vec_iff hAB hA'B' hAl1 hBl1 hA'l2 hB'l2).mp hpar12
    obtain ⟨s', hs'_eq⟩ := leftAffine_mem_param_of_ne hA'B' hA'l2 hB'l2 hC'l2
    set b' := t
    set c' := s' * t
    have hB'_eq : B' = (A'.1 + b' * (B.1 - A.1), A'.2 + b' * (B.2 - A.2)) := by
      have h1 := congrArg Prod.fst ht_eq; have h2 := congrArg Prod.snd ht_eq
      dsimp at h1 h2
      exact Prod.ext (by linear_combination h1) (by linear_combination h2)
    have hC'_eq : C' = (A'.1 + c' * (B.1 - A.1), A'.2 + c' * (B.2 - A.2)) := by
      have h1 := congrArg Prod.fst hs'_eq; have h2 := congrArg Prod.snd hs'_eq
      have ht1 := congrArg Prod.fst ht_eq; have ht2 := congrArg Prod.snd ht_eq
      dsimp at h1 h2 ht1 ht2
      exact Prod.ext
        (by simp only [c']; rw [mul_assoc, ← ht1]; linear_combination h1)
        (by simp only [c']; rw [mul_assoc, ← ht2]; linear_combination h2)
    have h1_rel : ((-1 : K) * (A'.1 - A.1) + 1 * (B.1 - A.1),
        (-1 : K) * (A'.2 - A.2) + 1 * (B.2 - A.2)) =
        (μ * (A'.1 - A.1) + (μ * b') * (B.1 - A.1),
        μ * (A'.2 - A.2) + (μ * b') * (B.2 - A.2)) := by
      have hx := congrArg Prod.fst hdir1; have hy := congrArg Prod.snd hdir1
      have hBx := congrArg Prod.fst hB'_eq; have hBy := congrArg Prod.snd hB'_eq
      dsimp at hx hy hBx hBy
      refine Prod.ext ?_ ?_
      · calc (-1 : K) * (A'.1 - A.1) + 1 * (B.1 - A.1) = B.1 - A'.1 := by ring
          _ = μ * (B'.1 - A.1) := hx
          _ = μ * (A'.1 - A.1) + (μ * b') * (B.1 - A.1) := by rw [hBx]; ring
      · calc (-1 : K) * (A'.2 - A.2) + 1 * (B.2 - A.2) = B.2 - A'.2 := by ring
          _ = μ * (B'.2 - A.2) := hy
          _ = μ * (A'.2 - A.2) + (μ * b') * (B.2 - A.2) := by rw [hBy]; ring
    obtain ⟨hμ1, hb'⟩ := leftAffine_coord_unique hv_nz hind h1_rel
    have h2_rel : ((-1 : K) * (A'.1 - A.1) + (c - b') * (B.1 - A.1),
        (-1 : K) * (A'.2 - A.2) + (c - b') * (B.2 - A.2)) =
        (ν * (A'.1 - A.1) + (ν * (c' - 1)) * (B.1 - A.1),
        ν * (A'.2 - A.2) + (ν * (c' - 1)) * (B.2 - A.2)) := by
      have hx := congrArg Prod.fst hdir2; have hy := congrArg Prod.snd hdir2
      have hBx := congrArg Prod.fst hB'_eq; have hBy := congrArg Prod.snd hB'_eq
      have hCx := congrArg Prod.fst hC'_eq; have hCy := congrArg Prod.snd hC'_eq
      have hcx := congrArg Prod.fst hc_eq; have hcy := congrArg Prod.snd hc_eq
      dsimp at hx hy hBx hBy hCx hCy hcx hcy
      refine Prod.ext ?_ ?_
      · calc (-1 : K) * (A'.1 - A.1) + (c - b') * (B.1 - A.1)
            = (A.1 + c * (B.1 - A.1)) - (A'.1 + b' * (B.1 - A.1)) := by ring
          _ = C.1 - B'.1 := by rw [hcx, hBx]
          _ = ν * (C'.1 - B.1) := hx
          _ = ν * ((A'.1 + c' * (B.1 - A.1)) - B.1) := by rw [hCx]
          _ = ν * (A'.1 - A.1) + (ν * (c' - 1)) * (B.1 - A.1) := by ring
      · calc (-1 : K) * (A'.2 - A.2) + (c - b') * (B.2 - A.2)
            = (A.2 + c * (B.2 - A.2)) - (A'.2 + b' * (B.2 - A.2)) := by ring
          _ = C.2 - B'.2 := by rw [hcy, hBy]
          _ = ν * (C'.2 - B.2) := hy
          _ = ν * ((A'.2 + c' * (B.2 - A.2)) - B.2) := by rw [hCy]
          _ = ν * (A'.2 - A.2) + (ν * (c' - 1)) * (B.2 - A.2) := by ring
    obtain ⟨hν1, hc'⟩ := leftAffine_coord_unique hv_nz hind h2_rel
    have hc'c : c' = -c := by
      have hb'_eq : b' = -1 := by
        rw [← hμ1] at hb'
        calc b' = -((-1 : K) * b') := by ring
          _ = -(1 : K) := by rw [← hb']
          _ = -1 := by ring
      rw [hb'_eq, ← hν1] at hc'
      calc c' = 1 - (-1 : K) * (c' - 1) := by ring
        _ = 1 - (c - (-1 : K)) := by rw [← hc']
        _ = -c := by ring
    refine ⟨-1, neg_ne_zero.mpr one_ne_zero, Prod.ext ?_ ?_⟩
    · have hCx := congrArg Prod.fst hC'_eq; have hcx := congrArg Prod.fst hc_eq
      dsimp at hCx hcx; rw [hc'c] at hCx; rw [hCx, hcx]; ring
    · have hCy := congrArg Prod.snd hC'_eq; have hcy := congrArg Prod.snd hc_eq
      dsimp at hCy hcy; rw [hc'c] at hCy; rw [hCy, hcy]; ring
  · set O := AffinePlane.interPoint hpar12
    have hOl1 : O ∈ l₁ := AffinePlane.interPoint_mem_left hpar12
    have hOl2 : O ∈ l₂ := AffinePlane.interPoint_mem_right hpar12
    have hOA : O ≠ A := fun e ↦ hAl2 (e ▸ hOl2)
    have hOA' : O ≠ A' := fun e ↦ hA'l1 (e ▸ hOl1)
    have hv_nz : (A'.1 - O.1, A'.2 - O.2) ≠ 0 := fun h ↦ hOA' (Prod.ext
      (sub_eq_zero.mp (congrArg Prod.fst h)).symm (sub_eq_zero.mp (congrArg Prod.snd h)).symm)
    have hind : ¬ ∃ c : K, (A.1 - O.1, A.2 - O.2) =
        (c * (A'.1 - O.1), c * (A'.2 - O.2)) := by
      rintro ⟨c, hc⟩
      have hl2 : l₂ = LeftAffineLine.mkDir O (A'.1 - O.1, A'.2 - O.2) hv_nz :=
        SetLike.coe_injective (leftAffine_line_eq_of_mem hOA' hOl2 hA'l2)
      apply hAl2; rw [hl2]; refine ⟨c, Prod.ext ?_ ?_⟩
      · have hx := congrArg Prod.fst hc; dsimp at hx; linear_combination hx
      · have hy := congrArg Prod.snd hc; dsimp at hy; linear_combination hy
    obtain ⟨b, hb_eq⟩ := leftAffine_mem_param_of_ne hOA hOl1 hAl1 hBl1
    obtain ⟨c, hc_eq⟩ := leftAffine_mem_param_of_ne hOA hOl1 hAl1 hCl1
    obtain ⟨b', hb'_eq⟩ := leftAffine_mem_param_of_ne hOA' hOl2 hA'l2 hB'l2
    obtain ⟨c', hc'_eq⟩ := leftAffine_mem_param_of_ne hOA' hOl2 hA'l2 hC'l2
    have h1_rel : (b * (A.1 - O.1) + (-1 : K) * (A'.1 - O.1),
        b * (A.2 - O.2) + (-1 : K) * (A'.2 - O.2)) =
        ((-μ) * (A.1 - O.1) + (μ * b') * (A'.1 - O.1),
        (-μ) * (A.2 - O.2) + (μ * b') * (A'.2 - O.2)) := by
      have hx := congrArg Prod.fst hdir1; have hy := congrArg Prod.snd hdir1
      have hBx := congrArg Prod.fst hb_eq; have hBy := congrArg Prod.snd hb_eq
      have hB'x := congrArg Prod.fst hb'_eq; have hB'y := congrArg Prod.snd hb'_eq
      dsimp at hx hy hBx hBy hB'x hB'y
      exact Prod.ext
        (by linear_combination -hBx + hx + μ * hB'x)
        (by linear_combination -hBy + hy + μ * hB'y)
    obtain ⟨h1a, h1b⟩ := leftAffine_coord_unique hv_nz hind h1_rel
    have h2_rel : (c * (A.1 - O.1) + (-b') * (A'.1 - O.1),
        c * (A.2 - O.2) + (-b') * (A'.2 - O.2)) =
        ((-(ν * b)) * (A.1 - O.1) + (ν * c') * (A'.1 - O.1),
        (-(ν * b)) * (A.2 - O.2) + (ν * c') * (A'.2 - O.2)) := by
      have hx := congrArg Prod.fst hdir2; have hy := congrArg Prod.snd hdir2
      have hBx := congrArg Prod.fst hb_eq; have hBy := congrArg Prod.snd hb_eq
      have hCx := congrArg Prod.fst hc_eq; have hCy := congrArg Prod.snd hc_eq
      have hB'x := congrArg Prod.fst hb'_eq; have hB'y := congrArg Prod.snd hb'_eq
      have hC'x := congrArg Prod.fst hc'_eq; have hC'y := congrArg Prod.snd hc'_eq
      dsimp at hx hy hBx hBy hCx hCy hB'x hB'y hC'x hC'y
      exact Prod.ext
        (by linear_combination -hCx + hB'x + hx - ν * hBx + ν * hC'x)
        (by linear_combination -hCy + hB'y + hy - ν * hBy + ν * hC'y)
    obtain ⟨h2a, h2b⟩ := leftAffine_coord_unique hv_nz hind h2_rel
    have hb'b : b' * b = 1 := by
      calc b' * b = b' * (-μ) := by rw [h1a]
        _ = -(μ * b') := by ring
        _ = -(-1) := by rw [← h1b]
        _ = 1 := by ring
    have hc'c : c' * c = 1 := by
      calc c' * c = c' * (-(ν * b)) := by rw [h2a]
        _ = -(ν * c') * b := by ring
        _ = -(-b') * b := by rw [← h2b]
        _ = b' * b := by ring
        _ = 1 := hb'b
    have hc_nz : c ≠ 0 := fun hc0 ↦ by
      rw [hc0, mul_zero] at hc'c
      exact zero_ne_one hc'c
    refine ⟨-c, neg_ne_zero.mpr hc_nz, Prod.ext ?_ ?_⟩
    · have hCx := congrArg Prod.fst hc_eq; have hC'x := congrArg Prod.fst hc'_eq
      dsimp at hCx hC'x
      rw [hCx, hC'x]
      calc (O.1 + c * (A.1 - O.1)) - A'.1
          = c * (A.1 - O.1) - 1 * (A'.1 - O.1) := by ring
        _ = c * (A.1 - O.1) - (c' * c) * (A'.1 - O.1) := by rw [hc'c]
        _ = (-c) * ((O.1 + c' * (A'.1 - O.1)) - A.1) := by ring
    · have hCy := congrArg Prod.snd hc_eq; have hC'y := congrArg Prod.snd hc'_eq
      dsimp at hCy hC'y
      rw [hCy, hC'y]
      calc (O.2 + c * (A.2 - O.2)) - A'.2
          = c * (A.2 - O.2) - 1 * (A'.2 - O.2) := by ring
        _ = c * (A.2 - O.2) - (c' * c) * (A'.2 - O.2) := by rw [hc'c]
        _ = (-c) * ((O.2 + c' * (A'.2 - O.2)) - A.2) := by ring

private def affineSubspaceOfLeftAffine {K : Type*} [Field K] (l : LeftAffineLine K) :
    AffineSubspace K (K × K) where
  carrier := l.carrier
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    obtain ⟨q₀, v, hv, hl⟩ := l.exists_param
    change p₁ ∈ l.carrier at hp₁; change p₂ ∈ l.carrier at hp₂; change p₃ ∈ l.carrier at hp₃
    rw [hl] at hp₁ hp₂ hp₃ ⊢
    rcases hp₁ with ⟨t₁, rfl⟩; rcases hp₂ with ⟨t₂, rfl⟩; rcases hp₃ with ⟨t₃, rfl⟩
    refine ⟨c * (t₁ - t₂) + t₃, Prod.ext ?_ ?_⟩
    · dsimp; ring
    · dsimp; ring

private lemma finrank_affineSubspaceOfLeftAffine {K : Type*} [Field K] (l : LeftAffineLine K) :
    Module.finrank K (affineSubspaceOfLeftAffine l).direction = 1 := by
  obtain ⟨q₀, v, hv, hl⟩ := l.exists_param
  have hdir : (affineSubspaceOfLeftAffine l).direction = Submodule.span K {v} := by
    have hq₀ : q₀ ∈ affineSubspaceOfLeftAffine l := by
      change q₀ ∈ l.carrier; rw [hl]; exact ⟨0, by simp⟩
    ext w
    rw [AffineSubspace.mem_direction_iff_eq_vsub_right hq₀, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      change p ∈ l.carrier at hp
      rw [hl] at hp
      rcases hp with ⟨t, rfl⟩
      refine ⟨t, Prod.ext ?_ ?_⟩ <;> simp [vsub_eq_sub]
    · rintro ⟨t, rfl⟩
      refine ⟨t • v +ᵥ q₀, ?_, by simp⟩
      change t • v +ᵥ q₀ ∈ l.carrier
      rw [hl]
      refine ⟨t, Prod.ext ?_ ?_⟩ <;> simp [add_comm]
  rw [hdir]
  exact finrank_span_singleton hv

private def leftAffineOfCoord {K : Type*} [Field K] (s : AffinePlaneLine K) : LeftAffineLine K where
  carrier := (s.val : Set (K × K))
  exists_param := by
    have hs_ne : s.val ≠ ⊥ := fun hbot ↦ by
      have hd := s.property; rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hd
      exact zero_ne_one hd
    obtain ⟨p₀, hp₀⟩ := (AffineSubspace.nonempty_iff_ne_bot s.val).mpr hs_ne
    obtain ⟨⟨v, hv_mem⟩, hv₀, hv_span⟩ := finrank_eq_one_iff'.mp s.property
    refine ⟨p₀, v, Subtype.coe_ne_coe.mpr hv₀, ?_⟩
    ext p; constructor
    · intro hp
      have hdir : p -ᵥ p₀ ∈ s.val.direction := AffineSubspace.vsub_mem_direction hp hp₀
      obtain ⟨t, ht⟩ := hv_span ⟨p -ᵥ p₀, hdir⟩
      have htv : t • v = p - p₀ := congrArg Subtype.val ht
      have h1 := congrArg Prod.fst htv; have h2 := congrArg Prod.snd htv
      dsimp at h1 h2
      refine ⟨t, Prod.ext ?_ ?_⟩ <;> [linear_combination -h1; linear_combination -h2]
    · rintro ⟨t, rfl⟩
      have hmem : t • v +ᵥ p₀ ∈ s.val :=
        AffineSubspace.vadd_mem_of_mem_direction (s.val.direction.smul_mem t hv_mem) hp₀
      have hp : (p₀.1 + t * v.1, p₀.2 + t * v.2) = t • v +ᵥ p₀ :=
        Prod.ext (by dsimp; ring) (by dsimp; ring)
      exact hp ▸ hmem

/-- Over any field `K`, `(K × K, LeftAffineLine K)` is canonically isomorphic to
`(K × K, AffinePlaneLine K)`. -/
def leftAffineIsoCoord (K : Type*) [Field K] :
    Iso (K × K) (LeftAffineLine K) (K × K) (AffinePlaneLine K) where
  pointEquiv := Equiv.refl (K × K)
  lineEquiv :=
    { toFun := fun l ↦ ⟨affineSubspaceOfLeftAffine l, finrank_affineSubspaceOfLeftAffine l⟩
      invFun := leftAffineOfCoord
      left_inv := fun _ ↦ SetLike.coe_injective rfl
      right_inv := fun _ ↦ SetLike.coe_injective rfl }
  mem_iff' := Iff.rfl

/-- Applying `(leftAffineIsoCoord K).pointEquiv` is the identity on `K × K`. -/
@[simp] lemma leftAffineIsoCoord_pointEquiv (K : Type*) [Field K] :
    (leftAffineIsoCoord K).pointEquiv = Equiv.refl (K × K) := by
  unfold leftAffineIsoCoord; rfl

end LeftAffineModel

section XAxisArithmetic

/-- Distinctness of `(0, 0)` and `(1, 0)` in `D × D` over a division ring `D`. -/
lemma xAxisO_ne_xAxisI (D : Type*) [DivisionRing D] :
    ((0 : D), (0 : D)) ≠ ((1 : D), (0 : D)) := fun h ↦
  zero_ne_one (congrArg Prod.fst h)

/-- Membership on the `x`-axis `lineOf (LeftAffineLine D) (xAxisO_ne_xAxisI D)` is equivalent to
having second coordinate `0`. -/
lemma mem_xAxis_iff {D : Type*} [DivisionRing D] (p : D × D) :
    p ∈ lineOf (LeftAffineLine D) (xAxisO_ne_xAxisI D) ↔ p.2 = 0 := by
  have hv : ((1 : D), (0 : D)) ≠ 0 := by simp
  have hl : lineOf (LeftAffineLine D) (xAxisO_ne_xAxisI D) =
      LeftAffineLine.mkDir ((0 : D), (0 : D)) ((1 : D), (0 : D)) hv :=
    (eq_lineOf (L := LeftAffineLine D) (h := xAxisO_ne_xAxisI D)
      (⟨(0 : D), by simp⟩ : ((0 : D), (0 : D)) ∈ LeftAffineLine.mkDir _ _ hv)
      (⟨(1 : D), by simp⟩ : ((1 : D), (0 : D)) ∈ LeftAffineLine.mkDir _ _ hv)).symm
  rw [hl, LeftAffineLine.mem_mkDir]
  constructor
  · rintro ⟨t, rfl⟩; simp
  · intro hp2; refine ⟨p.1, Prod.ext (by simp) (by simp [hp2])⟩

/-- Point `(x, 0)` on the `x`-axis `lineOf (LeftAffineLine D) (xAxisO_ne_xAxisI D)`. -/
def LeftAffineLine.xAxisPoint {D : Type*} [DivisionRing D] (x : D) :
    AffinePlane.LinePoint (lineOf (LeftAffineLine D) (xAxisO_ne_xAxisI D)) :=
  ⟨(x, 0), (mem_xAxis_iff (x, 0)).mpr rfl⟩

/-- Canonical bijection between `D` and the `x`-axis of `(D × D, LeftAffineLine D)`. -/
def LeftAffineLine.xAxisEquiv (D : Type*) [DivisionRing D] :
    D ≃ AffinePlane.LinePoint (lineOf (LeftAffineLine D) (xAxisO_ne_xAxisI D)) where
  toFun := LeftAffineLine.xAxisPoint
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl ((mem_xAxis_iff p.val).mp p.property).symm)

/-- Applying `LeftAffineLine.xAxisEquiv D` yields `(x, 0)`. -/
@[simp] lemma LeftAffineLine.xAxisEquiv_apply {D : Type*} [DivisionRing D] (x : D) :
    ((LeftAffineLine.xAxisEquiv D x : D × D)) = (x, 0) := by
  unfold LeftAffineLine.xAxisEquiv LeftAffineLine.xAxisPoint; rfl

/-- Applying `(LeftAffineLine.xAxisEquiv D).symm` extracts the first coordinate. -/
@[simp] lemma LeftAffineLine.xAxisEquiv_symm_apply {D : Type*} [DivisionRing D]
    (p : AffinePlane.LinePoint (lineOf (LeftAffineLine D) (xAxisO_ne_xAxisI D))) :
    (LeftAffineLine.xAxisEquiv D).symm p = p.val.1 := by
  unfold LeftAffineLine.xAxisEquiv; rfl

/-- Zero on the `x`-axis corresponds to `0 : D`. -/
@[simp] lemma LeftAffineLine.lineZero_xAxis (D : Type*) [DivisionRing D] :
    AffinePlane.lineZero (LeftAffineLine D) (xAxisO_ne_xAxisI D) =
      LeftAffineLine.xAxisEquiv D 0 := by
  ext1; rw [AffinePlane.lineZero_def, LeftAffineLine.xAxisEquiv_apply]

/-- Unit on the `x`-axis corresponds to `1 : D`. -/
@[simp] lemma LeftAffineLine.lineOne_xAxis (D : Type*) [DivisionRing D] :
    AffinePlane.lineOne (LeftAffineLine D) (xAxisO_ne_xAxisI D) =
      LeftAffineLine.xAxisEquiv D 1 := by
  ext1; rw [AffinePlane.lineOne_def, LeftAffineLine.xAxisEquiv_apply]

private lemma leftAffine_mem_parallelThrough_iff {D : Type*} [DivisionRing D] {l : LeftAffineLine D}
    {a b q x : D × D} (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) :
    x ∈ parallelThrough q (directionOf (D × D) l) ↔
      ∃ t : D, x = (q.1 + t * (b.1 - a.1), q.2 + t * (b.2 - a.2)) := by
  have hv : (b.1 - a.1, b.2 - a.2) ≠ 0 := fun h ↦ hab (Prod.ext
    (sub_eq_zero.mp (congrArg Prod.fst h)).symm (sub_eq_zero.mp (congrArg Prod.snd h)).symm)
  have hl : l = LeftAffineLine.mkDir a (b.1 - a.1, b.2 - a.2) hv :=
    SetLike.coe_injective (leftAffine_line_eq_of_mem hab ha hb)
  have hpt : parallelThrough q (directionOf (D × D) l) =
      LeftAffineLine.mkDir q (b.1 - a.1, b.2 - a.2) hv := by
    refine (eq_parallelThrough_iff.mpr ⟨(⟨0, by simp⟩ : q ∈ LeftAffineLine.mkDir q _ hv), ?_⟩).symm
    rw [directionOf_eq_iff, hl]
    exact (leftAffine_parallel_iff_dir hv hv).mpr ⟨1, one_ne_zero, by simp⟩
  rw [hpt, LeftAffineLine.mem_mkDir]

/-- Geometric addition `lineAdd` on the `x`-axis coincides with addition in `D` for any off-axis
point `B₁`. -/
theorem LeftAffineLine.lineAdd_xAxis {D : Type*} [DivisionRing D] {B₁ : D × D}
    (hB₁ : B₁ ∉ lineOf (LeftAffineLine D) (xAxisO_ne_xAxisI D)) (x y : D) :
    AffinePlane.lineAdd (xAxisO_ne_xAxisI D) hB₁
        (LeftAffineLine.xAxisEquiv D x) (LeftAffineLine.xAxisEquiv D y) =
      LeftAffineLine.xAxisEquiv D (x + y) := by
  symm
  rw [AffinePlane.eq_lineAdd_iff]
  simp only [LeftAffineLine.xAxisEquiv_apply]
  have hOB₁ : ((0 : D), (0 : D)) ≠ B₁ :=
    fun e ↦ hB₁ (e ▸ mem_lineOf_left (xAxisO_ne_xAxisI D))
  have hBB₁ : ((y : D), (0 : D)) ≠ B₁ :=
    fun e ↦ hB₁ (e ▸ (LeftAffineLine.xAxisEquiv D y).property)
  refine ⟨(x + B₁.1, B₁.2), ?_, ?_, ?_⟩
  · rw [leftAffine_mem_parallelThrough_iff (xAxisO_ne_xAxisI D)
      (mem_lineOf_left (xAxisO_ne_xAxisI D)) (mem_lineOf_right (xAxisO_ne_xAxisI D))]
    refine ⟨x, Prod.ext (by simp [add_comm]) (by simp)⟩
  · rw [leftAffine_mem_parallelThrough_iff hOB₁ (mem_lineOf_left hOB₁) (mem_lineOf_right hOB₁)]
    refine ⟨1, Prod.ext (by simp) (by simp)⟩
  · rw [leftAffine_mem_parallelThrough_iff hBB₁ (mem_lineOf_left hBB₁) (mem_lineOf_right hBB₁)]
    refine ⟨-1, Prod.ext (by dsimp; noncomm_ring) (by dsimp; noncomm_ring)⟩

/-- Geometric multiplication `lineMul` on the `x`-axis coincides with multiplication in `D` for any
off-axis point `B₁`. -/
theorem LeftAffineLine.lineMul_xAxis {D : Type*} [DivisionRing D] {B₁ : D × D}
    (hB₁ : B₁ ∉ lineOf (LeftAffineLine D) (xAxisO_ne_xAxisI D)) (x y : D) :
    AffinePlane.lineMul (xAxisO_ne_xAxisI D) hB₁
        (LeftAffineLine.xAxisEquiv D x) (LeftAffineLine.xAxisEquiv D y) =
      LeftAffineLine.xAxisEquiv D (x * y) := by
  symm
  rw [AffinePlane.eq_lineMul_iff]
  simp only [LeftAffineLine.xAxisEquiv_apply]
  have hOB₁ : ((0 : D), (0 : D)) ≠ B₁ :=
    fun e ↦ hB₁ (e ▸ mem_lineOf_left (xAxisO_ne_xAxisI D))
  have hIB₁ : ((1 : D), (0 : D)) ≠ B₁ :=
    fun e ↦ hB₁ (e ▸ mem_lineOf_right (xAxisO_ne_xAxisI D))
  have hBB₁ : ((y : D), (0 : D)) ≠ B₁ :=
    fun e ↦ hB₁ (e ▸ (LeftAffineLine.xAxisEquiv D y).property)
  refine ⟨(x * B₁.1, x * B₁.2), ?_, ?_, ?_⟩
  · rw [leftAffine_mem_parallelThrough_iff hIB₁ (mem_lineOf_left hIB₁) (mem_lineOf_right hIB₁)]
    refine ⟨x, Prod.ext (by dsimp; noncomm_ring) (by dsimp; noncomm_ring)⟩
  · change ((x * B₁.1, x * B₁.2) : D × D) ∈ (lineOf (LeftAffineLine D) hOB₁).carrier
    rw [leftAffine_line_eq_of_mem hOB₁ (mem_lineOf_left hOB₁) (mem_lineOf_right hOB₁)]
    exact ⟨x, Prod.ext (by simp) (by simp)⟩
  · rw [leftAffine_mem_parallelThrough_iff hBB₁ (mem_lineOf_left hBB₁) (mem_lineOf_right hBB₁)]
    refine ⟨-x, Prod.ext (by dsimp; noncomm_ring) (by dsimp; noncomm_ring)⟩

/-- On `(D × D, LeftAffineLine D)`, geometric `lineAdd` and `lineMul` on the `x`-axis satisfy the
skew-field axioms `Configuration.IsSkewFieldOps` unconditionally for every off-axis `B₁`. -/
theorem LeftAffineLine.isSkewFieldOps_xAxis (D : Type*) [DivisionRing D] {B₁ : D × D}
    (hB₁ : B₁ ∉ lineOf (LeftAffineLine D) (xAxisO_ne_xAxisI D)) :
    IsSkewFieldOps (AffinePlane.LinePoint (lineOf (LeftAffineLine D) (xAxisO_ne_xAxisI D)))
      (AffinePlane.lineZero (LeftAffineLine D) (xAxisO_ne_xAxisI D))
      (AffinePlane.lineOne (LeftAffineLine D) (xAxisO_ne_xAxisI D))
      (AffinePlane.lineAdd (xAxisO_ne_xAxisI D) hB₁)
      (AffinePlane.lineMul (xAxisO_ne_xAxisI D) hB₁) := by
  let e := LeftAffineLine.xAxisEquiv D
  have hforall : ∀ P : AffinePlane.LinePoint (lineOf (LeftAffineLine D) (xAxisO_ne_xAxisI D)),
      ∃ x : D, P = e x := fun P ↦ ⟨e.symm P, (e.apply_symm_apply P).symm⟩
  rw [isSkewFieldOps_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B C
    obtain ⟨a, rfl⟩ := hforall A; obtain ⟨b, rfl⟩ := hforall B; obtain ⟨c, rfl⟩ := hforall C
    simp [e, LeftAffineLine.lineAdd_xAxis, add_assoc]
  · intro A B
    obtain ⟨a, rfl⟩ := hforall A; obtain ⟨b, rfl⟩ := hforall B
    simp [e, LeftAffineLine.lineAdd_xAxis, add_comm]
  · intro A
    obtain ⟨a, rfl⟩ := hforall A
    refine ⟨by simp [e, LeftAffineLine.lineAdd_xAxis], e (-a),
      by simp [e, LeftAffineLine.lineAdd_xAxis]⟩
  · intro A B C
    obtain ⟨a, rfl⟩ := hforall A; obtain ⟨b, rfl⟩ := hforall B; obtain ⟨c, rfl⟩ := hforall C
    simp [e, LeftAffineLine.lineMul_xAxis, mul_assoc]
  · intro A
    obtain ⟨a, rfl⟩ := hforall A
    simp [e, LeftAffineLine.lineMul_xAxis]
  · intro A hA
    obtain ⟨a, rfl⟩ := hforall A
    have ha : a ≠ 0 := fun h ↦ hA (by simp [e, h])
    refine ⟨e a⁻¹, ?_, ?_⟩
    · simp [e, LeftAffineLine.lineMul_xAxis, mul_inv_cancel₀ ha]
    · simp [e, LeftAffineLine.lineMul_xAxis, inv_mul_cancel₀ ha]
  · intro A B C
    obtain ⟨a, rfl⟩ := hforall A; obtain ⟨b, rfl⟩ := hforall B; obtain ⟨c, rfl⟩ := hforall C
    simp [e, LeftAffineLine.lineAdd_xAxis, LeftAffineLine.lineMul_xAxis,
      left_distrib, right_distrib]

/-- Over any field `K`, `(K × K, AffinePlaneLine K)` is Desarguesian. -/
instance isDesarguesian_coord (K : Type*) [Field K] :
    IsDesarguesian (K × K) (AffinePlaneLine K) :=
  (leftAffineIsoCoord K).symm.isDesarguesian_of_target

/-- Over any field `K`, `(K × K, AffinePlaneLine K)` is Pappian. -/
instance isPappian_coord (K : Type*) [Field K] :
    IsPappian (K × K) (AffinePlaneLine K) :=
  (leftAffineIsoCoord K).symm.isPappian_of_target

end XAxisArithmetic

end Configuration

end
