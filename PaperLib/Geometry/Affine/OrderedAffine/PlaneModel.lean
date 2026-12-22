module

public import PaperLib.Geometry.Affine.OrderedAffine.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Directed Affine Lines in Ordered-Field Planes

Canonical geometric models of von Plato's constructive directed-line axioms inside affine spaces
over linearly ordered fields, planar characterization of convergence via unique intersection,
dimension sharpness, and concrete Euclidean plane witnesses, proved under standard Lean axioms.

## Main definitions

- Direction ray spans: `raySpan`.
- Directed affine lines: `DirectedAffineLine`, `DirectedAffineLine.rev`,
  `DirectedAffineLine.Undir`.
- Euclidean plane witnesses: `xAxisLine`, `shiftedXAxisLine`, `revXAxisLine`, `yAxisLine`.

## Main results

- Ray-span properties: `raySpan_rayOfNeZero`, `raySpan_neg`, `raySpan_ne_bot`,
  `finrank_raySpan`, `raySpan_eq_iff`.
- Relational characterizations and axioms: `dir_directedAffineLine_iff`,
  `opp_directedAffineLine_iff`, `con_directedAffineLine_iff_direction_ne`,
  `axiomI5_directedAffineLine`, `axiomI6_directedAffineLine`, `axiomI7_directedAffineLine`,
  `axiomI8_directedAffineLine`, `isVonPlatoDirected_directedAffineLine`.
- Planar convergence and dimension sharpness: `con_of_existsUnique_mem`,
  `con_directedAffineLine_iff_existsUnique_mem`, `not_con_of_finrank_le_one`,
  `exists_con_and_disjoint_of_three_le_finrank`.
- Euclidean plane witness results: `isVonPlatoDirected_euclideanPlane`,
  `disjoint_xAxisLine_shiftedXAxisLine`, `dir_xAxisLine_shiftedXAxisLine`,
  `opp_xAxisLine_revXAxisLine`, `con_xAxisLine_yAxisLine`,
  `inter_xAxisLine_yAxisLine_eq_singleton_zero`, `existsUnique_mem_xAxisLine_yAxisLine`.

## References

- Jan von Plato, *A constructive theory of ordered affine geometry*, Indag. Math. (N.S.) 9(4),
  549–562, 1998, DOI `10.1016/S0019-3577(98)80034-7`.
- Jan von Plato, *The axioms of constructive geometry*, Ann. Pure Appl. Logic 76(2), 169–200,
  1995, DOI `10.1016/0168-0072(95)00005-2`.
* Dafa Li, *Simplifying the axiomatization for the order affine geometry*, arXiv:2205.05162
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.OrderedAffineGeometry

/-! ### Direction rays and ray spans -/

section RaySpan

variable {k V : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [AddCommGroup V] [Module k V]

variable (k) in
/-- The one-dimensional linear subspace spanned by any nonzero representative of a direction ray
`r : Module.Ray k V`. -/
def raySpan (r : Module.Ray k V) : Submodule k V :=
  Quotient.lift (fun v : RayVector k V ↦ Submodule.span k {(v : V)})
    (fun v₁ v₂ h ↦ by
      obtain ⟨c, hcpos, hc⟩ := (equiv_iff_sameRay.mp h).exists_pos_left v₁.property v₂.property
      apply le_antisymm
      · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
        have hv₁_eq : (v₁ : V) = c⁻¹ • (v₂ : V) := by rw [← hc, inv_smul_smul₀ hcpos.ne']
        rw [hv₁_eq]
        exact Submodule.smul_mem _ c⁻¹ (Submodule.mem_span_singleton_self (v₂ : V))
      · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hc]
        exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (v₁ : V)))
    r

/-- The ray span of the ray determined by a nonzero vector `v` is the span of `{v}`. -/
@[simp]
theorem raySpan_rayOfNeZero (v : V) (hv : v ≠ 0) :
    raySpan k (rayOfNeZero k v hv) = Submodule.span k {v} :=
  (rfl)

/-- Negating a direction ray preserves its ray span. -/
@[simp]
theorem raySpan_neg (r : Module.Ray k V) : raySpan k (-r) = raySpan k r := by
  induction r using Module.Ray.ind with | h v hv =>
  rw [neg_rayOfNeZero, raySpan_rayOfNeZero, raySpan_rayOfNeZero, ← Set.neg_singleton,
    Submodule.span_neg]

/-- Every direction ray spans a nontrivial linear subspace. -/
theorem raySpan_ne_bot (r : Module.Ray k V) : raySpan k r ≠ ⊥ := by
  induction r using Module.Ray.ind with | h v hv =>
  rw [raySpan_rayOfNeZero]
  simp [hv]

/-- Every ray span has dimension `1` over the ordered base field `k`. -/
@[simp]
theorem finrank_raySpan (r : Module.Ray k V) : Module.finrank k (raySpan k r) = 1 := by
  induction r using Module.Ray.ind with | h v hv =>
  rw [raySpan_rayOfNeZero, finrank_span_singleton hv]

/-- Two direction rays span the same linear subspace if and only if they are equal or opposite. -/
theorem raySpan_eq_iff {r₁ r₂ : Module.Ray k V} :
    raySpan k r₁ = raySpan k r₂ ↔ r₁ = r₂ ∨ r₁ = -r₂ := by
  constructor
  · intro h
    induction r₁ using Module.Ray.ind with | h v₁ hv₁ =>
    induction r₂ using Module.Ray.ind with | h v₂ hv₂ =>
    rw [raySpan_rayOfNeZero, raySpan_rayOfNeZero] at h
    have hv₁_mem : v₁ ∈ Submodule.span k {v₂} := h ▸ Submodule.mem_span_singleton_self v₁
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv₁_mem
    have hc_ne : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hv₁ hc.symm
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · right
      rw [neg_rayOfNeZero, ray_eq_iff, ← exists_pos_right_iff_sameRay hv₁ (neg_ne_zero.mpr hv₂)]
      refine ⟨-c, neg_pos.mpr hc_neg, ?_⟩
      rw [smul_neg, neg_smul, neg_neg, hc]
    · exact False.elim (hc_ne rfl)
    · left
      rw [ray_eq_iff, ← exists_pos_left_iff_sameRay hv₁ hv₂]
      refine ⟨c⁻¹, inv_pos.mpr hc_pos, ?_⟩
      rw [← hc, inv_smul_smul₀ hc_pos.ne']
  · rintro (rfl | rfl)
    · rfl
    · exact raySpan_neg _

end RaySpan

/-! ### Directed affine lines over linearly ordered fields -/

/-- A directed affine line in an affine space `P` over a linearly ordered field `k`, consisting of
an affine subspace whose direction equals the span of a chosen direction ray. -/
@[ext]
structure DirectedAffineLine (k V P : Type*)
    [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] where
  /-- The underlying one-dimensional affine subspace of `P`. -/
  subspace : AffineSubspace k P
  /-- The orientation ray in `V` parallel to `subspace`. -/
  ray : Module.Ray k V
  /-- Compatibility ensuring the direction submodule of `subspace` equals `raySpan k ray`. -/
  direction_eq : subspace.direction = raySpan k ray

section DirectedAffineLine

variable {k V P : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [AddCommGroup V] [Module k V] [AddTorsor V P]

namespace DirectedAffineLine

/-- Orientation reversal of a directed affine line, preserving the underlying affine subspace
while negating the direction ray. -/
def rev (l : DirectedAffineLine k V P) : DirectedAffineLine k V P where
  subspace := l.subspace
  ray := -l.ray
  direction_eq := by rw [l.direction_eq, raySpan_neg]

/-- Reversing a directed affine line preserves its underlying affine subspace. -/
@[simp]
theorem rev_subspace (l : DirectedAffineLine k V P) : l.rev.subspace = l.subspace :=
  (rfl)

/-- Reversing a directed affine line negates its direction ray. -/
@[simp]
theorem rev_ray (l : DirectedAffineLine k V P) : l.rev.ray = -l.ray :=
  (rfl)

/-- Reversing a directed affine line twice returns the original line. -/
@[simp]
theorem rev_rev (l : DirectedAffineLine k V P) : l.rev.rev = l := by
  ext <;> simp

/-- Every directed affine line has a nonempty underlying affine subspace. -/
theorem nonempty_subspace (l : DirectedAffineLine k V P) : (l.subspace : Set P).Nonempty := by
  rw [AffineSubspace.nonempty_iff_ne_bot]
  intro hbot
  have hdir : l.subspace.direction = ⊥ := by rw [hbot, AffineSubspace.direction_bot]
  rw [l.direction_eq] at hdir
  exact raySpan_ne_bot l.ray hdir

/-- Two directed affine lines are unequally directed (`Undir`) when their direction rays are
distinct. -/
def Undir (l₁ l₂ : DirectedAffineLine k V P) : Prop :=
  l₁.ray ≠ l₂.ray

/-- Definitional unfolding of `DirectedAffineLine.Undir`. -/
theorem undir_def (l₁ l₂ : DirectedAffineLine k V P) :
    Undir l₁ l₂ = (l₁.ray ≠ l₂.ray) :=
  (rfl)

/-- Two directed affine lines are unequally directed if and only if their direction rays are
distinct. -/
@[simp, grind =]
theorem undir_iff {l₁ l₂ : DirectedAffineLine k V P} :
    Undir l₁ l₂ ↔ l₁.ray ≠ l₂.ray :=
  Iff.rfl

end DirectedAffineLine

/-- Two directed affine lines are equally directed if and only if they have the same direction
ray. -/
theorem dir_directedAffineLine_iff {l₁ l₂ : DirectedAffineLine k V P} :
    Dir DirectedAffineLine.Undir l₁ l₂ ↔ l₁.ray = l₂.ray := by
  rw [dir_iff, DirectedAffineLine.undir_iff, not_ne_iff]

/-- Two directed affine lines are oppositely directed if and only if their direction rays are
negations of each other. -/
theorem opp_directedAffineLine_iff {l₁ l₂ : DirectedAffineLine k V P} :
    Opp DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂ ↔ l₁.ray = -l₂.ray := by
  rw [opp_iff, DirectedAffineLine.undir_iff, DirectedAffineLine.rev_ray, not_ne_iff]

/-- Two directed affine lines converge if and only if their underlying affine subspaces have
distinct directions. -/
theorem con_directedAffineLine_iff_direction_ne {l₁ l₂ : DirectedAffineLine k V P} :
    Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂ ↔
      l₁.subspace.direction ≠ l₂.subspace.direction := by
  rw [con_iff, DirectedAffineLine.undir_iff, DirectedAffineLine.undir_iff,
    DirectedAffineLine.rev_ray, l₁.direction_eq, l₂.direction_eq,
    ne_eq (a := raySpan k l₁.ray), raySpan_eq_iff, not_or]

variable (k V P)

/-- Directed affine lines satisfy von Plato's axiom I.5 (irreflexivity of unequal direction). -/
theorem axiomI5_directedAffineLine :
    AxiomI5 (DirectedAffineLine.Undir (k := k) (V := V) (P := P)) := by
  rw [axiomI5_iff]
  intro l
  rw [DirectedAffineLine.undir_iff, not_ne_iff]

/-- Directed affine lines satisfy von Plato's axiom I.6 (cotransitivity of unequal direction). -/
theorem axiomI6_directedAffineLine :
    AxiomI6 (DirectedAffineLine.Undir (k := k) (V := V) (P := P)) := by
  rw [axiomI6_iff]
  intro l₁ l₂ h₁₂ l₃
  rw [DirectedAffineLine.undir_iff] at h₁₂ ⊢
  by_cases h₁₃ : l₁.ray = l₃.ray
  · exact Or.inr (fun h₂₃ ↦ h₁₂ (h₁₃.trans h₂₃.symm))
  · exact Or.inl h₁₃

/-- Directed affine lines satisfy von Plato's axiom I.7 (cotransitivity of convergence). -/
theorem axiomI7_directedAffineLine :
    AxiomI7 (DirectedAffineLine.Undir (k := k) (V := V) (P := P)) DirectedAffineLine.rev := by
  rw [axiomI7_iff_con]
  intro l₁ l₂ l₃ h₁₂
  rw [con_directedAffineLine_iff_direction_ne] at h₁₂ ⊢
  rw [con_directedAffineLine_iff_direction_ne]
  by_cases h₁₃ : l₁.subspace.direction = l₃.subspace.direction
  · exact Or.inr (fun h₂₃ ↦ h₁₂ (h₁₃.trans h₂₃.symm))
  · exact Or.inl h₁₃

/-- Directed affine lines satisfy von Plato's axiom I.8 (separation from the reversed ray). -/
theorem axiomI8_directedAffineLine :
    AxiomI8 (DirectedAffineLine.Undir (k := k) (V := V) (P := P)) DirectedAffineLine.rev := by
  rw [axiomI8_iff]
  intro l₁ l₂
  rw [DirectedAffineLine.undir_iff, DirectedAffineLine.undir_iff, DirectedAffineLine.rev_ray]
  by_cases h : l₁.ray = l₂.ray
  · exact Or.inr (h ▸ l₂.ray.ne_neg_self)
  · exact Or.inl h

/-- For any linearly ordered field `k`, `k`-vector space `V`, and affine space `P`, the space of
directed affine lines forms a von Plato directed-line system. -/
theorem isVonPlatoDirected_directedAffineLine :
    IsVonPlatoDirected
      (DirectedAffineLine.Undir (k := k) (V := V) (P := P)) DirectedAffineLine.rev := by
  rw [isVonPlatoDirected_iff]
  exact ⟨axiomI5_directedAffineLine k V P, axiomI6_directedAffineLine k V P,
    axiomI7_directedAffineLine k V P, axiomI8_directedAffineLine k V P⟩

variable {k V P}

/-! ### Planar convergence and dimension sharpness -/

/-- In any dimension, if two directed affine lines intersect in a unique point, then they
converge. -/
theorem con_of_existsUnique_mem {l₁ l₂ : DirectedAffineLine k V P}
    (huniq : ∃! p : P, p ∈ l₁.subspace ∧ p ∈ l₂.subspace) :
    Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂ := by
  rw [con_directedAffineLine_iff_direction_ne]
  intro hdir
  rcases huniq with ⟨p, ⟨hp₁, hp₂⟩, hp_uniq⟩
  have hne_bot : l₁.subspace.direction ≠ ⊥ := by
    rw [l₁.direction_eq]
    exact raySpan_ne_bot l₁.ray
  obtain ⟨v, hv_mem, hv_ne⟩ := l₁.subspace.direction.ne_bot_iff.mp hne_bot
  have hvp₁ : v +ᵥ p ∈ l₁.subspace := AffineSubspace.vadd_mem_of_mem_direction hv_mem hp₁
  have hvp₂ : v +ᵥ p ∈ l₂.subspace :=
    AffineSubspace.vadd_mem_of_mem_direction (hdir ▸ hv_mem) hp₂
  have hvp_eq : v +ᵥ p = p := hp_uniq (v +ᵥ p) ⟨hvp₁, hvp₂⟩
  have hv_zero : v = 0 := by
    calc
      v = (v +ᵥ p) -ᵥ p := (vadd_vsub v p).symm
      _ = p -ᵥ p := congrArg (· -ᵥ p) hvp_eq
      _ = 0 := vsub_self p
  exact hv_ne hv_zero

/-- In a two-dimensional affine plane (`Module.finrank k V = 2`), two directed affine lines
converge if and only if their underlying affine subspaces intersect in a unique point. -/
theorem con_directedAffineLine_iff_existsUnique_mem
    (hdim : Module.finrank k V = 2) (l₁ l₂ : DirectedAffineLine k V P) :
    Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂ ↔
      ∃! p : P, p ∈ l₁.subspace ∧ p ∈ l₂.subspace := by
  constructor
  · intro hcon
    have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hdim
    have hne : l₁.subspace.direction ≠ l₂.subspace.direction :=
      con_directedAffineLine_iff_direction_ne.mp hcon
    have hd₁ : Module.finrank k l₁.subspace.direction = 1 := by
      rw [l₁.direction_eq, finrank_raySpan]
    have hd₂ : Module.finrank k l₂.subspace.direction = 1 := by
      rw [l₂.direction_eq, finrank_raySpan]
    have hdisj : Disjoint l₁.subspace.direction l₂.subspace.direction := by
      rw [disjoint_iff, eq_bot_iff]
      intro v hv
      by_contra hv₀
      have h₁ := eq_span_singleton_of_mem_of_finrank_eq_one hd₁ hv.1 hv₀
      have h₂ := eq_span_singleton_of_mem_of_finrank_eq_one hd₂ hv.2 hv₀
      exact hne (h₁.trans h₂.symm)
    have hcompl : IsCompl l₁.subspace.direction l₂.subspace.direction :=
      (Submodule.isCompl_iff_disjoint l₁.subspace.direction l₂.subspace.direction
        (by rw [hdim, hd₁, hd₂])).mpr hdisj
    obtain ⟨p, hp⟩ := AffineSubspace.inter_eq_singleton_of_nonempty_of_isCompl
      l₁.nonempty_subspace l₂.nonempty_subspace hcompl
    refine ⟨p, ?_, fun q hq ↦ ?_⟩
    · have hp_mem : p ∈ (l₁.subspace : Set P) ∩ l₂.subspace := by
        rw [hp]
        exact Set.mem_singleton p
      exact hp_mem
    · have hq_mem : q ∈ (l₁.subspace : Set P) ∩ l₂.subspace := hq
      rw [hp, Set.mem_singleton_iff] at hq_mem
      exact hq_mem
  · exact con_of_existsUnique_mem

/-- When `V` is finite-dimensional with `Module.finrank k V ≤ 1`, no two directed affine lines
converge. -/
theorem not_con_of_finrank_le_one [Module.Finite k V] (hdim : Module.finrank k V ≤ 1)
    (l₁ l₂ : DirectedAffineLine k V P) :
    ¬ Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂ := by
  rw [con_directedAffineLine_iff_direction_ne, not_ne_iff]
  have hd₁ : Module.finrank k l₁.subspace.direction = 1 := by
    rw [l₁.direction_eq, finrank_raySpan]
  have hd₂ : Module.finrank k l₂.subspace.direction = 1 := by
    rw [l₂.direction_eq, finrank_raySpan]
  have hle : Module.finrank k l₁.subspace.direction ≤ Module.finrank k V :=
    Submodule.finrank_le _
  have hV1 : Module.finrank k V = 1 := by omega
  have htop₁ : l₁.subspace.direction = ⊤ :=
    Submodule.eq_top_iff_finrank_eq.mpr (hd₁.trans hV1.symm)
  have htop₂ : l₂.subspace.direction = ⊤ :=
    Submodule.eq_top_iff_finrank_eq.mpr (hd₂.trans hV1.symm)
  exact htop₁.trans htop₂.symm

/-- In dimension at least `3`, there exist convergent directed affine lines whose underlying
affine subspaces are disjoint (skew lines). -/
theorem exists_con_and_disjoint_of_three_le_finrank (hdim : 3 ≤ Module.finrank k V) :
    ∃ l₁ l₂ : DirectedAffineLine k V P,
      Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂ ∧
        Disjoint (l₁.subspace : Set P) l₂.subspace := by
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank hdim
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P)
  have hb₀ : b 0 ≠ 0 := hb.ne_zero 0
  have hb₁ : b 1 ≠ 0 := hb.ne_zero 1
  let l₁ : DirectedAffineLine k V P :=
    { subspace := AffineSubspace.mk' p₀ (Submodule.span k {b 0})
      ray := rayOfNeZero k (b 0) hb₀
      direction_eq := by rw [AffineSubspace.direction_mk', raySpan_rayOfNeZero] }
  let l₂ : DirectedAffineLine k V P :=
    { subspace := AffineSubspace.mk' (b 2 +ᵥ p₀) (Submodule.span k {b 1})
      ray := rayOfNeZero k (b 1) hb₁
      direction_eq := by rw [AffineSubspace.direction_mk', raySpan_rayOfNeZero] }
  refine ⟨l₁, l₂, ?_, ?_⟩
  · rw [con_directedAffineLine_iff_direction_ne]
    intro hdir
    have hmem : b 0 ∈ Submodule.span k {b 1} := by
      have h0 : b 0 ∈ l₁.subspace.direction := by
        change b 0 ∈ (AffineSubspace.mk' p₀ (Submodule.span k {b 0})).direction
        rw [AffineSubspace.direction_mk']
        exact Submodule.mem_span_singleton_self (b 0)
      rw [hdir] at h0
      simpa [l₂, AffineSubspace.direction_mk'] using h0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hsum : (1 : k) • b 0 + (-c) • b 1 + (0 : k) • b 2 = 0 := by
      rw [one_smul, neg_smul, zero_smul, add_zero, hc, add_neg_cancel]
    have hcoeff := (linearIndependent_iff'.mp hb) Finset.univ ![1, -c, 0] (by
      rw [Fin.sum_univ_three]
      change (1 : k) • b 0 + (-c) • b 1 + (0 : k) • b 2 = 0
      exact hsum) 0 (Finset.mem_univ 0)
    change (1 : k) = 0 at hcoeff
    exact one_ne_zero hcoeff
  · rw [Set.disjoint_left]
    intro q hq₁ hq₂
    have hq₁' : q -ᵥ p₀ ∈ Submodule.span k {b 0} := hq₁
    have hq₂' : q -ᵥ (b 2 +ᵥ p₀) ∈ Submodule.span k {b 1} := hq₂
    obtain ⟨t₁, ht₁⟩ := Submodule.mem_span_singleton.mp hq₁'
    obtain ⟨t₂, ht₂⟩ := Submodule.mem_span_singleton.mp hq₂'
    have hsum : t₁ • b 0 + (-t₂) • b 1 + (-1 : k) • b 2 = 0 := by
      have hvsub : (q -ᵥ p₀) - (q -ᵥ (b 2 +ᵥ p₀)) = b 2 := by
        rw [vsub_vadd_eq_vsub_sub, sub_sub_cancel]
      rw [← ht₁, ← ht₂] at hvsub
      calc
        t₁ • b 0 + (-t₂) • b 1 + (-1 : k) • b 2
          = (t₁ • b 0 - t₂ • b 1) - b 2 := by
              rw [neg_smul, neg_smul, one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]
        _ = b 2 - b 2 := by rw [hvsub]
        _ = 0 := sub_self (b 2)
    have hcoeff := (linearIndependent_iff'.mp hb) Finset.univ ![t₁, -t₂, -1] (by
      rw [Fin.sum_univ_three]
      change t₁ • b 0 + (-t₂) • b 1 + (-1 : k) • b 2 = 0
      exact hsum) 2 (Finset.mem_univ 2)
    change (-1 : k) = 0 at hcoeff
    exact neg_ne_zero.mpr one_ne_zero hcoeff

end DirectedAffineLine

/-! ### Concrete Euclidean plane witnesses -/

section EuclideanWitnesses

/-- The directed `x`-axis in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`), oriented along `(1, 0)`. -/
noncomputable def xAxisLine :
    DirectedAffineLine ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  subspace := AffineSubspace.mk' 0 (Submodule.span ℝ {!₂[1, 0]})
  ray := rayOfNeZero ℝ !₂[1, 0] (by
    intro h
    have h0 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 =
        (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (· 0) h
    norm_num at h0)
  direction_eq := by rw [AffineSubspace.direction_mk', raySpan_rayOfNeZero]

/-- The shifted horizontal line `(0, 1) + ℝ (1, 0)` in `ℝ²`, oriented along `(1, 0)`. -/
noncomputable def shiftedXAxisLine :
    DirectedAffineLine ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  subspace := AffineSubspace.mk' !₂[0, 1] (Submodule.span ℝ {!₂[1, 0]})
  ray := rayOfNeZero ℝ !₂[1, 0] (by
    intro h
    have h0 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 =
        (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (· 0) h
    norm_num at h0)
  direction_eq := by rw [AffineSubspace.direction_mk', raySpan_rayOfNeZero]

/-- The reversed `x`-axis in `ℝ²`, oriented along `-(1, 0)`. -/
noncomputable def revXAxisLine :
    DirectedAffineLine ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  xAxisLine.rev

/-- Definitional unfolding of `revXAxisLine`. -/
theorem revXAxisLine_def : revXAxisLine = xAxisLine.rev :=
  (rfl)

/-- The directed `y`-axis in `ℝ²`, oriented along `(0, 1)`. -/
noncomputable def yAxisLine :
    DirectedAffineLine ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  subspace := AffineSubspace.mk' 0 (Submodule.span ℝ {!₂[0, 1]})
  ray := rayOfNeZero ℝ !₂[0, 1] (by
    intro h
    have h1 : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 =
        (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (· 1) h
    norm_num at h1)
  direction_eq := by rw [AffineSubspace.direction_mk', raySpan_rayOfNeZero]

private lemma mem_xAxisLine_subspace_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ xAxisLine.subspace ↔ p 1 = 0 := by
  rw [xAxisLine, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    simp
  · intro hp1
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp [hp1]

private lemma mem_shiftedXAxisLine_subspace_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ shiftedXAxisLine.subspace ↔ p 1 = 1 := by
  rw [shiftedXAxisLine, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    have h1 := congrArg (· 1) ht
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at h1
    change t * 0 = p 1 - 1 at h1
    linarith
  · intro hp1
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp [hp1]

private lemma mem_yAxisLine_subspace_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ yAxisLine.subspace ↔ p 0 = 0 := by
  rw [yAxisLine, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    simp
  · intro hp0
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp [hp0]
    · simp

/-- Directed affine lines in the Euclidean plane `ℝ²` satisfy von Plato's directed-line axioms
I.5–I.8. -/
theorem isVonPlatoDirected_euclideanPlane :
    IsVonPlatoDirected
      (DirectedAffineLine.Undir (k := ℝ) (V := EuclideanSpace ℝ (Fin 2))
        (P := EuclideanSpace ℝ (Fin 2)))
      DirectedAffineLine.rev :=
  isVonPlatoDirected_directedAffineLine ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))

/-- The directed `x`-axis and its parallel translate `shiftedXAxisLine` have disjoint underlying
affine subspaces. -/
theorem disjoint_xAxisLine_shiftedXAxisLine :
    Disjoint (xAxisLine.subspace : Set (EuclideanSpace ℝ (Fin 2))) shiftedXAxisLine.subspace := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [SetLike.mem_coe, mem_xAxisLine_subspace_iff] at hp₁
  rw [SetLike.mem_coe, mem_shiftedXAxisLine_subspace_iff] at hp₂
  linarith

/-- The directed `x`-axis and its parallel translate `shiftedXAxisLine` are distinct. -/
theorem xAxisLine_ne_shiftedXAxisLine : xAxisLine ≠ shiftedXAxisLine := by
  intro h
  have hsub : xAxisLine.subspace = shiftedXAxisLine.subspace :=
    congrArg DirectedAffineLine.subspace h
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ xAxisLine.subspace :=
    mem_xAxisLine_subspace_iff.mpr rfl
  rw [hsub, mem_shiftedXAxisLine_subspace_iff] at h0
  norm_num at h0

/-- The directed `x`-axis and its parallel translate `shiftedXAxisLine` are equally directed. -/
theorem dir_xAxisLine_shiftedXAxisLine :
    Dir DirectedAffineLine.Undir xAxisLine shiftedXAxisLine :=
  dir_directedAffineLine_iff.mpr rfl

/-- The directed `x`-axis and its reversal `revXAxisLine` are distinct. -/
theorem xAxisLine_ne_revXAxisLine : xAxisLine ≠ revXAxisLine := by
  intro h
  have hray : xAxisLine.ray = revXAxisLine.ray := congrArg DirectedAffineLine.ray h
  exact xAxisLine.ray.ne_neg_self hray

/-- The directed `x`-axis and its reversal `revXAxisLine` are oppositely directed. -/
theorem opp_xAxisLine_revXAxisLine :
    Opp DirectedAffineLine.Undir DirectedAffineLine.rev xAxisLine revXAxisLine := by
  rw [opp_directedAffineLine_iff]
  change xAxisLine.ray = -(-xAxisLine.ray)
  rw [neg_neg]

/-- The directed `x`-axis and the reversed shifted line `shiftedXAxisLine.rev` have disjoint
underlying affine subspaces. -/
theorem disjoint_xAxisLine_shiftedXAxisLine_rev :
    Disjoint (xAxisLine.subspace : Set (EuclideanSpace ℝ (Fin 2)))
      shiftedXAxisLine.rev.subspace := by
  simpa only [DirectedAffineLine.rev_subspace] using disjoint_xAxisLine_shiftedXAxisLine

/-- The directed `x`-axis and the reversed shifted line `shiftedXAxisLine.rev` are oppositely
directed. -/
theorem opp_xAxisLine_shiftedXAxisLine_rev :
    Opp DirectedAffineLine.Undir DirectedAffineLine.rev xAxisLine shiftedXAxisLine.rev := by
  rw [opp_directedAffineLine_iff, DirectedAffineLine.rev_ray, neg_neg]
  rfl

/-- The directed `x`-axis and `y`-axis converge. -/
theorem con_xAxisLine_yAxisLine :
    Con DirectedAffineLine.Undir DirectedAffineLine.rev xAxisLine yAxisLine := by
  rw [con_directedAffineLine_iff_direction_ne]
  intro hdir
  have hdir_x : xAxisLine.subspace.direction = Submodule.span ℝ {!₂[(1 : ℝ), 0]} := by
    rw [xAxisLine, AffineSubspace.direction_mk']
  have hdir_y : yAxisLine.subspace.direction = Submodule.span ℝ {!₂[(0 : ℝ), 1]} := by
    rw [yAxisLine, AffineSubspace.direction_mk']
  have hmem :
      (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ Submodule.span ℝ {!₂[(0 : ℝ), 1]} := by
    rw [← hdir_y, ← hdir, hdir_x]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 := congrArg (· 0) hc
  norm_num at h0

/-- The underlying affine subspaces of `xAxisLine` and `yAxisLine` meet only at the origin. -/
theorem inter_xAxisLine_yAxisLine_eq_singleton_zero :
    (xAxisLine.subspace : Set (EuclideanSpace ℝ (Fin 2))) ∩ yAxisLine.subspace = {0} := by
  ext p
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff,
    mem_xAxisLine_subspace_iff, mem_yAxisLine_subspace_iff]
  constructor
  · rintro ⟨hp1, hp0⟩
    ext i
    fin_cases i
    · simp [hp0]
    · simp [hp1]
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- There exists a unique point lying on both `xAxisLine` and `yAxisLine`. -/
theorem existsUnique_mem_xAxisLine_yAxisLine :
    ∃! p : EuclideanSpace ℝ (Fin 2), p ∈ xAxisLine.subspace ∧ p ∈ yAxisLine.subspace := by
  refine ⟨0, ?_, fun q hq ↦ ?_⟩
  · exact ⟨mem_xAxisLine_subspace_iff.mpr rfl, mem_yAxisLine_subspace_iff.mpr rfl⟩
  · have hq_mem :
        q ∈ (xAxisLine.subspace : Set (EuclideanSpace ℝ (Fin 2))) ∩ yAxisLine.subspace := hq
    rw [inter_xAxisLine_yAxisLine_eq_singleton_zero, Set.mem_singleton_iff] at hq_mem
    exact hq_mem

end EuclideanWitnesses

end PaperLib.OrderedAffineGeometry
