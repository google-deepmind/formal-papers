module

public import TauCeti.Topology.PL.Map

/-!
# Polyhedral and Open-Cover Gluing and Strict Hierarchy Witnesses for PL Maps

Refining finite polyhedral decompositions along a finite cover of convex polyhedra glues
piecewise-affine maps across binary and finite polyhedral covers. Localizing finiteness along a
domain `s` via closedness of convex polyhedra upgrades this pasting principle to an equivalence for
piecewise-linear maps across locally finite polyhedral covers (and, by locality of `IsPLOn`, across
arbitrary open covers). Finally, three explicit real-line witnesses establish the strict inclusions
between continuous affine maps, globally piecewise-affine maps, globally piecewise-linear maps, and
continuous maps on `ℝ`.

## Main declarations

* `TauCeti.isPiecewiseAffineOn_of_finite_isConvexPolyhedron_cover`,
  `TauCeti.isPiecewiseAffineOn_iff_of_finite_isConvexPolyhedron_cover`: gluing and characterization
  of piecewise-affine maps across finite covers by convex polyhedra.
* `TauCeti.isPiecewiseAffineOn_of_union_isConvexPolyhedron`,
  `TauCeti.IsPiecewiseAffineOn.union_of_isConvexPolyhedron`,
  `TauCeti.isPiecewiseAffineOn_union_iff_of_isConvexPolyhedron`,
  `TauCeti.IsPiecewiseAffineOn.piecewise_of_isConvexPolyhedron`: binary polyhedral-cover and
  `Set.piecewise` gluing for piecewise-affine maps.
* `TauCeti.isPLOn_iff_of_locallyFinite_isConvexPolyhedron`,
  `LocallyFinite.isPLOn_iff_of_isConvexPolyhedron`,
  `TauCeti.isPLOn_inter_union_iff_of_isConvexPolyhedron`,
  `TauCeti.isPLOn_union_iff_of_isConvexPolyhedron`: characterization of piecewise-linear maps across
  locally finite and binary polyhedral covers.
* `TauCeti.isPLOn_iff_of_isOpen_cover`, `TauCeti.isPLOn_union_iff_of_isOpen`: characterization of
  piecewise-linear maps across arbitrary open covers and binary open unions.
* `TauCeti.isPiecewiseAffineOn_abs_univ`, `TauCeti.exists_isPiecewiseAffineOn_not_affine_real`:
  `x ↦ |x|` is globally piecewise affine on `ℝ` yet agrees with no continuous affine map.
* `TauCeti.not_isPLWithinAt_sq_zero`, `TauCeti.not_isPLOn_sq_univ`,
  `TauCeti.exists_continuous_not_isPLOn_real`: `x ↦ x ^ 2` is continuous on `ℝ` yet neither
  piecewise linear on `ℝ` nor piecewise linear within `ℝ` at `0`.
* `TauCeti.natSlopeRamp`, `TauCeti.isPLOn_natSlopeRamp_univ`,
  `TauCeti.not_isPiecewiseAffineOn_natSlopeRamp_univ`,
  `TauCeti.exists_isPLOn_not_isPiecewiseAffineOn_real`: explicit ramp map with integer breakpoints
  and unboundedly growing slopes that is globally piecewise linear on `ℝ` yet not globally piecewise
  affine on `ℝ`.
-/

public section

open Filter Set Topology

namespace TauCeti

section CoverGluing

variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- If a finite family of convex polyhedra `P : ι → Set E` covers `V` and `f : E → F` is piecewise
affine on each trace `V ∩ P i`, then `f` is piecewise affine on `V`. -/
theorem isPiecewiseAffineOn_of_finite_isConvexPolyhedron_cover {ι : Type*} [Finite ι]
    {P : ι → Set E} {f : E → F} {V : Set E}
    (hP : ∀ i, IsConvexPolyhedron (P i)) (hcov : V ⊆ ⋃ i, P i)
    (hf : ∀ i, IsPiecewiseAffineOn f (V ∩ P i)) : IsPiecewiseAffineOn f V := by
  choose n C A hC hCcov heq using fun i ↦ isPiecewiseAffineOn_iff.mp (hf i)
  refine isPiecewiseAffineOn_of_finite (ι := Σ i, Fin (n i))
    (C := fun q ↦ P q.1 ∩ C q.1 q.2) (A := fun q ↦ A q.1 q.2)
    (fun q ↦ (hP q.1).inter (hC q.1 q.2)) ?_ ?_
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hCcov i ⟨hx, hi⟩)
    exact mem_iUnion.mpr ⟨⟨i, j⟩, hi, hj⟩
  · rintro ⟨i, j⟩ x ⟨hxV, hxP, hxC⟩
    exact heq i j ⟨⟨hxV, hxP⟩, hxC⟩

/-- For a finite family of convex polyhedra `P : ι → Set E` covering `V`, a map `f : E → F` is
piecewise affine on `V` if and only if `f` is piecewise affine on `V ∩ P i` for every `i`. -/
theorem isPiecewiseAffineOn_iff_of_finite_isConvexPolyhedron_cover {ι : Type*} [Finite ι]
    {P : ι → Set E} {f : E → F} {V : Set E}
    (hP : ∀ i, IsConvexPolyhedron (P i)) (hcov : V ⊆ ⋃ i, P i) :
    IsPiecewiseAffineOn f V ↔ ∀ i, IsPiecewiseAffineOn f (V ∩ P i) :=
  ⟨fun h _ ↦ h.mono inter_subset_left,
    isPiecewiseAffineOn_of_finite_isConvexPolyhedron_cover hP hcov⟩

/-- If `P` and `Q` are convex polyhedra covering `V` and `f : E → F` is piecewise affine on
`V ∩ P` and on `V ∩ Q`, then `f` is piecewise affine on `V`. -/
theorem isPiecewiseAffineOn_of_union_isConvexPolyhedron {P Q V : Set E} {f : E → F}
    (hP : IsConvexPolyhedron P) (hQ : IsConvexPolyhedron Q) (hcov : V ⊆ P ∪ Q)
    (hfP : IsPiecewiseAffineOn f (V ∩ P)) (hfQ : IsPiecewiseAffineOn f (V ∩ Q)) :
    IsPiecewiseAffineOn f V :=
  isPiecewiseAffineOn_of_finite_isConvexPolyhedron_cover (ι := Bool)
    (P := fun b ↦ cond b P Q) (Bool.rec hQ hP)
    (fun _ hx ↦ (hcov hx).elim (fun hxP ↦ mem_iUnion.mpr ⟨true, hxP⟩)
      fun hxQ ↦ mem_iUnion.mpr ⟨false, hxQ⟩)
    (Bool.rec hfQ hfP)

/-- If `f : E → F` is piecewise affine on two convex polyhedra `P` and `Q`, then `f` is piecewise
affine on `P ∪ Q`. -/
theorem IsPiecewiseAffineOn.union_of_isConvexPolyhedron {P Q : Set E} {f : E → F}
    (hfP : IsPiecewiseAffineOn f P) (hfQ : IsPiecewiseAffineOn f Q)
    (hP : IsConvexPolyhedron P) (hQ : IsConvexPolyhedron Q) :
    IsPiecewiseAffineOn f (P ∪ Q) :=
  isPiecewiseAffineOn_of_union_isConvexPolyhedron hP hQ Subset.rfl
    (hfP.mono inter_subset_right) (hfQ.mono inter_subset_right)

/-- For convex polyhedra `P` and `Q`, a map `f : E → F` is piecewise affine on `P ∪ Q` if and only
if `f` is piecewise affine on `P` and on `Q`. -/
theorem isPiecewiseAffineOn_union_iff_of_isConvexPolyhedron {P Q : Set E} {f : E → F}
    (hP : IsConvexPolyhedron P) (hQ : IsConvexPolyhedron Q) :
    IsPiecewiseAffineOn f (P ∪ Q) ↔ IsPiecewiseAffineOn f P ∧ IsPiecewiseAffineOn f Q :=
  ⟨fun h ↦ ⟨h.mono subset_union_left, h.mono subset_union_right⟩,
    fun ⟨hfP, hfQ⟩ ↦ hfP.union_of_isConvexPolyhedron hfQ hP hQ⟩

/-- If `P` and `Q` are convex polyhedra covering `V`, `f` is piecewise affine on `V ∩ P`, `g` is
piecewise affine on `V ∩ Q`, and `f` and `g` agree on `V ∩ (P ∩ Q)`, then `P.piecewise f g` is
piecewise affine on `V`. -/
theorem IsPiecewiseAffineOn.piecewise_of_isConvexPolyhedron {P Q V : Set E}
    [∀ a, Decidable (a ∈ P)] {f g : E → F}
    (hf : IsPiecewiseAffineOn f (V ∩ P)) (hg : IsPiecewiseAffineOn g (V ∩ Q))
    (hP : IsConvexPolyhedron P) (hQ : IsConvexPolyhedron Q)
    (hfg : EqOn f g (V ∩ (P ∩ Q))) (hcov : V ⊆ P ∪ Q) :
    IsPiecewiseAffineOn (P.piecewise f g) V := by
  refine isPiecewiseAffineOn_of_union_isConvexPolyhedron hP hQ hcov
    (hf.congr fun x hx ↦ P.piecewise_eq_of_mem f g hx.2)
    (hg.congr fun x hx ↦ ?_)
  by_cases hxP : x ∈ P
  · exact (P.piecewise_eq_of_mem f g hxP).trans (hfg ⟨hx.1, hxP, hx.2⟩)
  · exact P.piecewise_eq_of_notMem f g hxP

/-- If `P : ι → Set E` is a family of convex polyhedra covering `s` that is locally finite along
`s`, then `f : E → F` is piecewise linear on `s` if and only if `f` is piecewise linear on
`s ∩ P i` for every `i`. -/
theorem isPLOn_iff_of_locallyFinite_isConvexPolyhedron {ι : Type*} {P : ι → Set E}
    {f : E → F} {s : Set E}
    (hlf : ∀ x ∈ s, ∃ U ∈ 𝓝 x, {i | (P i ∩ U).Nonempty}.Finite)
    (hP : ∀ i, IsConvexPolyhedron (P i)) (hcov : s ⊆ ⋃ i, P i) :
    IsPLOn f s ↔ ∀ i, IsPLOn f (s ∩ P i) := by
  refine ⟨fun hf i ↦ hf.mono inter_subset_left, fun hf ↦ isPLOn_iff.mpr fun x hx ↦ ?_⟩
  classical
  obtain ⟨U, hU, hJ⟩ := hlf x hx
  let Jx : Finset ι := hJ.toFinset.filter (x ∈ P ·)
  let Jno : Finset ι := hJ.toFinset.filter (x ∉ P ·)
  have hU' : U ∩ (⋂ i ∈ Jno, (P i)ᶜ) ∈ 𝓝 x :=
    inter_mem hU ((Finset.iInter_mem_sets Jno).mpr fun i hi ↦
      (hP i).isClosed.isOpen_compl.mem_nhds (Finset.mem_filter.mp hi).2)
  have hPLx : ∀ i : Jx, ∃ W ∈ 𝓝 x, IsPiecewiseAffineOn f ((s ∩ P i.val) ∩ W) := fun i ↦ by
    have hxi : x ∈ s ∩ P i.val := ⟨hx, (Finset.mem_filter.mp i.property).2⟩
    obtain ⟨V, hV, hPA⟩ := isPLOn_iff.mp (hf i.val) x hxi
    obtain ⟨W, hW, hWV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
    exact ⟨W, hW, hPA.mono fun y hy ↦ hWV ⟨hy.2, hy.1⟩⟩
  choose W hW hPA using hPLx
  let U₀ : Set E := (U ∩ ⋂ i ∈ Jno, (P i)ᶜ) ∩ ⋂ i : Jx, W i
  have hU₀ : U₀ ∈ 𝓝 x := inter_mem hU' (Filter.iInter_mem.mpr hW)
  refine ⟨s ∩ U₀, inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hU₀),
    isPiecewiseAffineOn_of_finite_isConvexPolyhedron_cover (ι := Jx) (P := fun i ↦ P i.val)
      (fun i ↦ hP i.val) ?_ ?_⟩
  · rintro y ⟨hys, ⟨hyU, hyJno⟩, -⟩
    obtain ⟨i, hyP⟩ := mem_iUnion.mp (hcov hys)
    have hiJ : i ∈ hJ.toFinset := hJ.mem_toFinset.mpr ⟨y, hyP, hyU⟩
    by_cases hxi : x ∈ P i
    · exact mem_iUnion.mpr ⟨⟨i, Finset.mem_filter.mpr ⟨hiJ, hxi⟩⟩, hyP⟩
    · exact False.elim ((mem_iInter₂.mp hyJno i (Finset.mem_filter.mpr ⟨hiJ, hxi⟩)) hyP)
  · intro i
    refine (hPA i).mono fun y hy ↦ ⟨⟨hy.1.1, hy.2⟩, mem_iInter.mp hy.1.2.2 i⟩

/-- For a globally locally finite family `P : ι → Set E` of convex polyhedra covering `s`, a map
`f : E → F` is piecewise linear on `s` if and only if `f` is piecewise linear on `s ∩ P i` for
every `i`. -/
theorem _root_.LocallyFinite.isPLOn_iff_of_isConvexPolyhedron {ι : Type*} {P : ι → Set E}
    {f : E → F} {s : Set E} (hlf : LocallyFinite P)
    (hP : ∀ i, IsConvexPolyhedron (P i)) (hcov : s ⊆ ⋃ i, P i) :
    IsPLOn f s ↔ ∀ i, IsPLOn f (s ∩ P i) :=
  isPLOn_iff_of_locallyFinite_isConvexPolyhedron (fun x _ ↦ hlf x) hP hcov

/-- For convex polyhedra `P` and `Q` and any subset `s : Set E`, `f : E → F` is piecewise linear
on `s ∩ (P ∪ Q)` if and only if `f` is piecewise linear on `s ∩ P` and on `s ∩ Q`. -/
theorem isPLOn_inter_union_iff_of_isConvexPolyhedron {P Q s : Set E} {f : E → F}
    (hP : IsConvexPolyhedron P) (hQ : IsConvexPolyhedron Q) :
    IsPLOn f (s ∩ (P ∪ Q)) ↔ IsPLOn f (s ∩ P) ∧ IsPLOn f (s ∩ Q) := by
  have hiff :=
    (locallyFinite_of_finite (fun b : Bool ↦ cond b P Q)).isPLOn_iff_of_isConvexPolyhedron
      (s := s ∩ (P ∪ Q)) (f := f) (Bool.rec hQ hP)
      (fun _ hx ↦ hx.2.elim (fun hxP ↦ mem_iUnion.mpr ⟨true, hxP⟩)
        fun hxQ ↦ mem_iUnion.mpr ⟨false, hxQ⟩)
  have h1 : (s ∩ (P ∪ Q)) ∩ P = s ∩ P := by
    ext x
    simp only [mem_inter_iff, mem_union]
    tauto
  have h2 : (s ∩ (P ∪ Q)) ∩ Q = s ∩ Q := by
    ext x
    simp only [mem_inter_iff, mem_union]
    tauto
  rw [hiff, Bool.forall_bool, Bool.cond_false, Bool.cond_true, h1, h2, and_comm]

/-- For convex polyhedra `P` and `Q`, a map `f : E → F` is piecewise linear on `P ∪ Q` if and only
if `f` is piecewise linear on `P` and on `Q`. -/
theorem isPLOn_union_iff_of_isConvexPolyhedron {P Q : Set E} {f : E → F}
    (hP : IsConvexPolyhedron P) (hQ : IsConvexPolyhedron Q) :
    IsPLOn f (P ∪ Q) ↔ IsPLOn f P ∧ IsPLOn f Q := by
  simpa only [univ_inter] using
    isPLOn_inter_union_iff_of_isConvexPolyhedron (s := univ) (f := f) hP hQ

/-- If `U : ι → Set E` is an open cover of `s`, then `f : E → F` is piecewise linear on `s` if and
only if `f` is piecewise linear on `s ∩ U i` for every `i`. -/
theorem isPLOn_iff_of_isOpen_cover {ι : Type*} {U : ι → Set E} {f : E → F} {s : Set E}
    (hU : ∀ i, IsOpen (U i)) (hcov : s ⊆ ⋃ i, U i) :
    IsPLOn f s ↔ ∀ i, IsPLOn f (s ∩ U i) :=
  ⟨fun hf i ↦ hf.mono inter_subset_left, fun hf ↦
    isPLOn_of_locally fun x hx ↦ by
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov hx)
      exact ⟨U i, hU i, hxi, hf i⟩⟩

/-- For open subsets `U` and `W` of `E`, a map `f : E → F` is piecewise linear on `U ∪ W` if and
only if `f` is piecewise linear on `U` and on `W`. -/
theorem isPLOn_union_iff_of_isOpen {U W : Set E} {f : E → F}
    (hU : IsOpen U) (hW : IsOpen W) :
    IsPLOn f (U ∪ W) ↔ IsPLOn f U ∧ IsPLOn f W := by
  have hiff := isPLOn_iff_of_isOpen_cover (U := fun b : Bool ↦ cond b U W) (f := f) (s := U ∪ W)
    (Bool.rec hW hU)
    (fun _ hx ↦ hx.elim (fun hxU ↦ mem_iUnion.mpr ⟨true, hxU⟩)
      fun hxW ↦ mem_iUnion.mpr ⟨false, hxW⟩)
  rw [hiff, Bool.forall_bool, Bool.cond_false, Bool.cond_true, union_inter_cancel_right,
    union_inter_cancel_left, and_comm]

end CoverGluing

section Witnesses

/-- The absolute value `x ↦ |x|` is globally piecewise affine on `ℝ`. -/
theorem isPiecewiseAffineOn_abs_univ : IsPiecewiseAffineOn (fun x : ℝ ↦ |x|) univ := by
  let C : Bool → Set ℝ := fun b ↦ cond b (Iic 0) (Ici 0)
  let A : Bool → (ℝ →ᴬ[ℝ] ℝ) :=
    fun b ↦ cond b (-(ContinuousAffineMap.id ℝ ℝ)) (ContinuousAffineMap.id ℝ ℝ)
  refine isPiecewiseAffineOn_of_finite (C := C) (A := A) ?_ ?_ ?_
  · rintro (_ | _)
    · convert isConvexPolyhedron_setOf_le (-(ContinuousAffineMap.id ℝ ℝ)) using 1
      ext x
      simp [C]
    · convert isConvexPolyhedron_setOf_le (ContinuousAffineMap.id ℝ ℝ) using 1
      ext x
      simp [C]
  · intro x _
    rcases le_total x 0 with hx | hx
    · exact mem_iUnion.mpr ⟨true, hx⟩
    · exact mem_iUnion.mpr ⟨false, hx⟩
  · rintro (_ | _) x ⟨-, hx⟩
    · exact abs_of_nonneg hx
    · exact abs_of_nonpos hx

/-- Strict inclusion witness on `ℝ`: there exists a globally piecewise-affine map `ℝ → ℝ` that
agrees with no continuous affine map on `ℝ`. -/
theorem exists_isPiecewiseAffineOn_not_affine_real :
    ∃ f : ℝ → ℝ, IsPiecewiseAffineOn f univ ∧ ¬ ∃ A : ℝ →ᴬ[ℝ] ℝ, ∀ x, f x = A x :=
  ⟨fun x ↦ |x|, isPiecewiseAffineOn_abs_univ, not_exists_continuousAffineMap_eq_abs⟩

/-- The quadratic map `x ↦ x ^ 2` is not piecewise linear within `ℝ` at `0`. -/
theorem not_isPLWithinAt_sq_zero : ¬ IsPLWithinAt (fun x : ℝ ↦ x ^ 2) univ 0 := by
  intro h
  obtain ⟨V, hV, hPA⟩ := isPLWithinAt_univ.mp h
  obtain ⟨ε, hε, _, B, _, hB⟩ := hPA.isPLOn.exists_eqOn_Icc hV
  have h0 : B 0 = 0 ^ 2 := (hB ⟨le_rfl, by linarith⟩).symm
  have h1 : B ε = ε ^ 2 := (hB ⟨by linarith, by linarith⟩).symm
  have hmid : B (AffineMap.lineMap (0 : ℝ) ε (2⁻¹ : ℝ)) =
      (AffineMap.lineMap (0 : ℝ) ε (2⁻¹ : ℝ)) ^ 2 := by
    refine (hB ?_).symm
    rw [AffineMap.lineMap_apply_ring]
    exact ⟨by linarith, by linarith⟩
  rw [ContinuousAffineMap.apply_lineMap, h0, h1, AffineMap.lineMap_apply_ring,
    AffineMap.lineMap_apply_ring] at hmid
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  nlinarith

/-- The quadratic map `x ↦ x ^ 2` is not piecewise linear on `ℝ`. -/
theorem not_isPLOn_sq_univ : ¬ IsPLOn (fun x : ℝ ↦ x ^ 2) univ :=
  fun h ↦ not_isPLWithinAt_sq_zero (h.isPLWithinAt (mem_univ 0))

/-- Non-tautology witness on `ℝ`: there exists a continuous map `ℝ → ℝ` that is neither globally
piecewise linear on `ℝ` nor piecewise linear within `ℝ` at `0`. -/
theorem exists_continuous_not_isPLOn_real :
    ∃ g : ℝ → ℝ, Continuous g ∧ ¬ IsPLOn g univ ∧ ¬ IsPLWithinAt g univ 0 :=
  ⟨fun x ↦ x ^ 2, continuous_pow 2, not_isPLOn_sq_univ, not_isPLWithinAt_sq_zero⟩

/-- Continuous piecewise-linear ramp on `ℝ` vanishing on `(-∞, 0]` and having affine slope `n` on
each unit interval `[n, n + 1]` for `n : ℕ`. -/
noncomputable def natSlopeRamp (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else (⌊x⌋₊ : ℝ) * x - ((⌊x⌋₊ : ℝ) * ((⌊x⌋₊ : ℝ) + 1)) / 2

/-- Definitional expansion of `TauCeti.natSlopeRamp`. -/
theorem natSlopeRamp_def (x : ℝ) :
    natSlopeRamp x =
      if x ≤ 0 then 0 else (⌊x⌋₊ : ℝ) * x - ((⌊x⌋₊ : ℝ) * ((⌊x⌋₊ : ℝ) + 1)) / 2 := by
  rfl

/-- The ramp `natSlopeRamp` vanishes at every nonpositive real number `x ≤ 0`. -/
@[simp, grind =]
theorem natSlopeRamp_of_nonpos {x : ℝ} (hx : x ≤ 0) : natSlopeRamp x = 0 :=
  ite_eq_left hx

/-- On every unit interval `[n, n + 1]` (`n : ℕ`), `natSlopeRamp` agrees with the affine function
`x ↦ n * x - n * (n + 1) / 2` (including at both integer endpoints). -/
theorem natSlopeRamp_of_mem_Icc (n : ℕ) {x : ℝ} (hx : x ∈ Icc (n : ℝ) (n + 1)) :
    natSlopeRamp x = (n : ℝ) * x - ((n : ℝ) * ((n : ℝ) + 1)) / 2 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rcases n with _ | m
    · simp [natSlopeRamp]
    · have hpos : ¬ (((m + 1 : ℕ) : ℝ) ≤ 0) := not_le.mpr (by positivity)
      rw [natSlopeRamp, ite_eq_right hpos, Nat.floor_natCast]
  · have hpos : 0 < x := (Nat.cast_nonneg n).trans_lt hgt
    rw [natSlopeRamp, ite_eq_right (not_le.mpr hpos)]
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · have hfl : ⌊x⌋₊ = n := (Nat.floor_eq_iff hpos.le).mpr ⟨hx.1, hlt⟩
      rw [hfl]
    · have hnp1 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hnp1, Nat.floor_natCast]
      push_cast
      ring

/-- The ramp `natSlopeRamp` is globally piecewise linear on `ℝ`, witnessed by the locally finite
polyhedral cover `(-∞, 0]` together with `[n, n + 1]` (`n : ℕ`). -/
theorem isPLOn_natSlopeRamp_univ : IsPLOn natSlopeRamp univ := by
  let C : Option ℕ → Set ℝ
    | none => Iic 0
    | some n => Icc (n : ℝ) (n + 1)
  let A : Option ℕ → (ℝ →ᴬ[ℝ] ℝ)
    | none => 0
    | some n => (n : ℝ) • ContinuousAffineMap.id ℝ ℝ -
        ContinuousAffineMap.const ℝ ℝ (((n : ℝ) * ((n : ℝ) + 1)) / 2)
  refine isPLOn_of_locallyFinite (C := C) (A := A) ?_ ?_ ?_ ?_
  · intro x _
    refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_gt (x + 1)
    refine (insert none ((Finset.range M).image some : Finset (Option ℕ))).finite_toSet.subset ?_
    rintro (_ | n) ⟨y, hyC, hyU⟩
    · simp
    · simp only [Finset.mem_coe, Finset.mem_insert, Option.some.injEq, reduceCtorEq, false_or,
        Finset.mem_image, Finset.mem_range]
      exact ⟨n, Nat.cast_lt.mp ((hyC.1.trans_lt hyU.2).trans hM), rfl⟩
  · rintro (_ | n)
    · convert isConvexPolyhedron_setOf_le (ContinuousAffineMap.id ℝ ℝ) using 1
      ext x
      simp [C]
    · have h1 : IsConvexPolyhedron {x : ℝ | (ContinuousAffineMap.const ℝ ℝ (n : ℝ) -
          ContinuousAffineMap.id ℝ ℝ) x ≤ 0} := isConvexPolyhedron_setOf_le _
      have h2 : IsConvexPolyhedron {x : ℝ | (ContinuousAffineMap.id ℝ ℝ -
          ContinuousAffineMap.const ℝ ℝ ((n : ℝ) + 1)) x ≤ 0} := isConvexPolyhedron_setOf_le _
      convert h1.inter h2 using 1
      ext x
      simp [C]
  · intro x _
    by_cases hx : x ≤ 0
    · exact mem_iUnion.mpr ⟨none, hx⟩
    · have hx0 : 0 ≤ x := le_of_not_ge hx
      exact mem_iUnion.mpr ⟨some ⌊x⌋₊, Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
  · rintro (_ | n) x ⟨-, hxC⟩
    · exact natSlopeRamp_of_nonpos hxC
    · simpa [A, sub_eq_add_neg] using natSlopeRamp_of_mem_Icc n hxC

/-- The ramp `natSlopeRamp` is not globally piecewise affine on `ℝ`, because any finite family of
`N` affine pieces can realize at most `N` distinct slopes whereas `natSlopeRamp` has distinct
slopes `0, 1, …, N` on `[0, 1], …, [N, N + 1]`. -/
theorem not_isPiecewiseAffineOn_natSlopeRamp_univ :
    ¬ IsPiecewiseAffineOn natSlopeRamp univ := by
  intro hPA
  obtain ⟨N, C, B, _, hcov, heq⟩ := isPiecewiseAffineOn_iff.mp hPA
  have hcell (m : Fin (N + 1)) : ∃ i : Fin N, (B i).contLinear 1 = (m : ℝ) := by
    let pts : Fin (N + 1) → ℝ := fun k ↦ (m : ℝ) + (k : ℝ) / ((N : ℝ) + 1)
    have hmem_Icc (k : Fin (N + 1)) : pts k ∈ Icc ((m : ℝ)) ((m : ℝ) + 1) := by
      have hk : (k : ℝ) ≤ N := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hnonneg : 0 ≤ (k : ℝ) / ((N : ℝ) + 1) := by positivity
      refine ⟨by dsimp [pts]; linarith, ?_⟩
      dsimp [pts]
      have hdiv : (k : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hpos]
        linarith
      linarith
    choose idx hidx using fun k : Fin (N + 1) ↦ mem_iUnion.mp (hcov (mem_univ (pts k)))
    obtain ⟨k₁, k₂, hne, hidx_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simp)
    refine ⟨idx k₁, ?_⟩
    have hpts_ne : pts k₁ ≠ pts k₂ := by
      dsimp [pts]
      intro heq_pts
      have hpos : ((N : ℝ) + 1) ≠ 0 := by positivity
      have hk_eq : (k₁ : ℝ) = (k₂ : ℝ) :=
        (div_left_inj₀ hpos).mp (add_left_cancel heq_pts)
      exact hne (Fin.ext (Nat.cast_injective hk_eq))
    have hB1 : B (idx k₁) (pts k₁) = natSlopeRamp (pts k₁) :=
      (heq (idx k₁) ⟨mem_univ _, hidx k₁⟩).symm
    have hB2 : B (idx k₁) (pts k₂) = natSlopeRamp (pts k₂) :=
      (heq (idx k₁) ⟨mem_univ _, hidx_eq ▸ hidx k₂⟩).symm
    have hlin := (B (idx k₁)).contLinear_apply_vsub (pts k₁) (pts k₂)
    rw [vsub_eq_sub, vsub_eq_sub, hB1, hB2,
      natSlopeRamp_of_mem_Icc m (hmem_Icc k₁),
      natSlopeRamp_of_mem_Icc m (hmem_Icc k₂)] at hlin
    have hlin' : (pts k₁ - pts k₂) * (B (idx k₁)).contLinear 1 =
        (pts k₁ - pts k₂) * (m : ℝ) := by
      have hsmul : (B (idx k₁)).contLinear (pts k₁ - pts k₂) =
          (pts k₁ - pts k₂) * (B (idx k₁)).contLinear 1 := by
        simpa using (B (idx k₁)).contLinear.map_smul (pts k₁ - pts k₂) (1 : ℝ)
      linarith
    exact mul_left_cancel₀ (sub_ne_zero.mpr hpts_ne) hlin'
  choose f hf using hcell
  obtain ⟨m₁, m₂, hm_ne, hf_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hm_cast : ((m₁ : ℕ) : ℝ) = ((m₂ : ℕ) : ℝ) := by
    rw [← hf m₁, ← hf m₂, hf_eq]
  exact hm_ne (Fin.ext (Nat.cast_injective hm_cast))

/-- Strict inclusion witness on `ℝ`: there exists a map `ℝ → ℝ` that is globally piecewise linear
on `ℝ` yet is not globally piecewise affine on `ℝ`. -/
theorem exists_isPLOn_not_isPiecewiseAffineOn_real :
    ∃ h : ℝ → ℝ, IsPLOn h univ ∧ ¬ IsPiecewiseAffineOn h univ :=
  ⟨natSlopeRamp, isPLOn_natSlopeRamp_univ, not_isPiecewiseAffineOn_natSlopeRamp_univ⟩

end Witnesses

end TauCeti
