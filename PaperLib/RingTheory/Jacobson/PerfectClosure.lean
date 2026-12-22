module

public import TauCeti.RingTheory.Perfect.Colimit

/-!
# Canonical Algebra Structure and Finite Frobenius Stages of the Perfection

For any prime `p` and any commutative ring `R` in which `(p : R) = 0` (including the zero ring),
this module equips `TauCeti.ColimitPerfection R p hR` with its canonical `R`-algebra structure
induced by `TauCeti.ColimitPerfection.of R p hR`, proves the stage-image inclusion
`Set.range (mk R p hR n) ⊆ Set.range (mk R p hR (n + m))`, characterizes nontriviality via
`Nontrivial (TauCeti.ColimitPerfection R p hR) ↔ Nontrivial R` without reducedness hypotheses, and
establishes finite Frobenius-stage covers for finite subsets, finite indexed families, and pairs.
When `R` has prime characteristic `p` (`[CharP R p]`), it provides the parallel canonical
`R`-algebra structure, unconditional `Nontrivial (PerfectClosure R p)` instance (without requiring
`[IsReduced R]` or `[Nontrivial R]`), stage-image inclusion, and finite Frobenius-stage covers on
Mathlib's `PerfectClosure R p`, and upgrades `TauCeti.ColimitPerfection.ringEquivPerfectClosure`
to the canonical `R`-algebra equivalence `TauCeti.ColimitPerfection.algEquivPerfectClosure`.

## Main declarations

- `TauCeti.ColimitPerfection.instAlgebra`: canonical `R`-algebra structure on
  `TauCeti.ColimitPerfection R p hR` for `(hR : (p : R) = 0)`, together with
  `TauCeti.ColimitPerfection.algebraMap_eq_of` and `TauCeti.ColimitPerfection.algebraMap_apply`.
- `TauCeti.ColimitPerfection.range_mk_subset_range_mk_add`: stage-image inclusion
  `Set.range (mk R p hR n) ⊆ Set.range (mk R p hR (n + m))`.
- `TauCeti.ColimitPerfection.nontrivial_iff`, `TauCeti.ColimitPerfection.instNontrivial`,
  `TauCeti.ColimitPerfection.subsingleton_iff`, `TauCeti.ColimitPerfection.instSubsingleton`,
  `TauCeti.ColimitPerfection.instCharP`, `TauCeti.ColimitPerfection.instNontrivialOfCharP`:
  nontriviality and characteristic-`p` API for `TauCeti.ColimitPerfection R p hR` without
  reducedness hypotheses.
- `TauCeti.ColimitPerfection.exists_stage_cover`, `TauCeti.ColimitPerfection.exists_stage_family`,
  `TauCeti.ColimitPerfection.stageExponent`, `TauCeti.ColimitPerfection.stageExponent_def`,
  `TauCeti.ColimitPerfection.stageExponent_spec`,
  `TauCeti.ColimitPerfection.exists_common_stage_pair`: common finite Frobenius-stage covers in
  `TauCeti.ColimitPerfection R p hR`.
- `TauCeti.ColimitPerfection.algEquivPerfectClosure`,
  `TauCeti.ColimitPerfection.toRingEquiv_algEquivPerfectClosure`,
  `TauCeti.ColimitPerfection.algEquivPerfectClosure_apply`,
  `TauCeti.ColimitPerfection.algEquivPerfectClosure_of`,
  `TauCeti.ColimitPerfection.ringEquivPerfectClosure_mk`,
  `TauCeti.ColimitPerfection.algEquivPerfectClosure_mk`,
  `TauCeti.ColimitPerfection.algEquivPerfectClosure_symm_mk`: canonical `R`-algebra equivalence
  `TauCeti.ColimitPerfection R p hR ≃ₐ[R] PerfectClosure R p` under `[CharP R p]`.
- `PerfectClosure.instAlgebra`, `PerfectClosure.algebraMap_eq_of`,
  `PerfectClosure.algebraMap_apply`, `PerfectClosure.mk_add_iterate_frobenius`,
  `PerfectClosure.range_mk_subset_range_mk_add`, `PerfectClosure.instNontrivial`: canonical
  `R`-algebra structure, stage-shift and stage-image inclusion, and unconditional nontriviality on
  `PerfectClosure R p` under `[CharP R p]`.
- `PerfectClosure.exists_stage_cover`, `PerfectClosure.exists_stage_family`,
  `PerfectClosure.stageExponent`, `PerfectClosure.stageExponent_def`,
  `PerfectClosure.stageExponent_spec`, `PerfectClosure.exists_common_stage_pair`: common finite
  Frobenius-stage covers in `PerfectClosure R p`.
- `TauCeti.ColimitPerfection.nontrivial_zmod_two`,
  `TauCeti.ColimitPerfection.exists_common_stage_zmod_two`, `PerfectClosure.nontrivial_zmod_two`,
  `PerfectClosure.exists_common_stage_zmod_two`: concrete nontriviality and common Frobenius-stage
  witnesses over `ZMod 2`.
-/

@[expose] public section

namespace PerfectClosure

section StageCover

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/- Setting `priority := 50` keeps `instAlgebra` below `Ring.toIntAlgebra` (`100`) so `Algebra ℤ`
synthesizes `Ring.toIntAlgebra` and unifies with `AddCommGroup.toIntModule` at default
transparency. -/
/-- For a commutative ring `R` of prime characteristic `p`, the canonical `R`-algebra structure on
`PerfectClosure R p` induced by `PerfectClosure.of R p`. -/
instance (priority := 50) instAlgebra : Algebra R (PerfectClosure R p) :=
  (PerfectClosure.of R p).toAlgebra

/-- For a commutative ring `R` of prime characteristic `p`, `algebraMap R (PerfectClosure R p)`
coincides with `PerfectClosure.of R p`. -/
@[simp, grind =]
theorem algebraMap_eq_of : algebraMap R (PerfectClosure R p) = PerfectClosure.of R p :=
  rfl

/-- For a commutative ring `R` of prime characteristic `p`, `algebraMap R (PerfectClosure R p)`
sends `x : R` to the zero-th Frobenius stage element `PerfectClosure.mk R p (0, x)`. -/
theorem algebraMap_apply (x : R) :
    algebraMap R (PerfectClosure R p) x = PerfectClosure.mk R p (0, x) :=
  rfl

/-- Advancing the Frobenius stage by `m` while applying the `m`-th iterate of Frobenius leaves
the equivalence class in `PerfectClosure R p` unchanged. -/
@[simp, grind =]
theorem mk_add_iterate_frobenius (n m : ℕ) (x : R) :
    PerfectClosure.mk R p (n + m, (frobenius R p)^[m] x) = PerfectClosure.mk R p (n, x) := by
  rw [Nat.add_comm n m]
  exact (PerfectClosure.R.sound R p m n x _ rfl).symm

/-- In `PerfectClosure R p`, the image of the `n`-th Frobenius stage map is contained in the image
of the `(n + m)`-th Frobenius stage map. -/
theorem range_mk_subset_range_mk_add (n m : ℕ) :
    Set.range (fun x : R ↦ PerfectClosure.mk R p (n, x)) ⊆
      Set.range (fun x : R ↦ PerfectClosure.mk R p (n + m, x)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(frobenius R p)^[m] x, mk_add_iterate_frobenius R p n m x⟩

/-- For any commutative ring `R` of prime characteristic `p`, `PerfectClosure R p` is nontrivial
(without requiring `IsReduced R` or a separate `Nontrivial R` assumption). -/
instance (priority := 90) instNontrivial : Nontrivial (PerfectClosure R p) := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  refine ⟨⟨0, 1, fun h ↦ (zero_ne_one : (0 : R) ≠ 1) ?_⟩⟩
  have hcast : ((0 : ℕ) : PerfectClosure R p) = (1 : ℕ) := by simpa using h
  simpa using (PerfectClosure.natCast_eq_iff R p 0 1).mp hcast

/-- Every finite subset `s` of `PerfectClosure R p` is contained in a single finite Frobenius
stage `{mk R p (E, x) | x : R}`. -/
theorem exists_stage_cover (s : Finset (PerfectClosure R p)) :
    ∃ E : ℕ, ∀ z ∈ s, ∃ x : R, PerfectClosure.mk R p (E, x) = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | insert w s _ ih =>
    rcases ih with ⟨E₁, hE₁⟩
    rcases PerfectClosure.mk_surjective R p w with ⟨⟨E₂, x₂⟩, rfl⟩
    refine ⟨E₁ + E₂, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzs
    · rw [Nat.add_comm E₁ E₂]
      exact ⟨(frobenius R p)^[E₁] x₂, mk_add_iterate_frobenius R p E₂ E₁ x₂⟩
    · rcases hE₁ z hzs with ⟨x₁, rfl⟩
      exact ⟨(frobenius R p)^[E₂] x₁, mk_add_iterate_frobenius R p E₁ E₂ x₁⟩

/-- Every finite family `z : ι → PerfectClosure R p` admits a common Frobenius stage exponent
`E : ℕ` and lifts `x : ι → R` with `PerfectClosure.mk R p (E, x i) = z i` for all `i`. -/
theorem exists_stage_family {ι : Type*} [Finite ι] (z : ι → PerfectClosure R p) :
    ∃ (E : ℕ) (x : ι → R), ∀ i : ι, PerfectClosure.mk R p (E, x i) = z i := by
  cases nonempty_fintype ι
  classical
  obtain ⟨E, hE⟩ := exists_stage_cover R p (Finset.univ.image z)
  choose x hx using fun i : ι ↦ hE (z i) (Finset.mem_image_of_mem z (Finset.mem_univ i))
  exact ⟨E, x, hx⟩

/-- A chosen Frobenius stage exponent `E : ℕ` covering a finite subset `s` of
`PerfectClosure R p`. -/
noncomputable def stageExponent (s : Finset (PerfectClosure R p)) : ℕ :=
  (exists_stage_cover R p s).choose

/-- Explicit unfolding equation for `PerfectClosure.stageExponent`. -/
theorem stageExponent_def (s : Finset (PerfectClosure R p)) :
    stageExponent R p s = (exists_stage_cover R p s).choose :=
  rfl

/-- Every element of a finite subset `s` of `PerfectClosure R p` is represented at the Frobenius
stage `PerfectClosure.stageExponent R p s`. -/
theorem stageExponent_spec (s : Finset (PerfectClosure R p)) :
    ∀ z ∈ s, ∃ x : R, PerfectClosure.mk R p (stageExponent R p s, x) = z :=
  (exists_stage_cover R p s).choose_spec

/-- Any two elements `z₁, z₂` of `PerfectClosure R p` admit a common Frobenius stage exponent
`E : ℕ`. -/
theorem exists_common_stage_pair (z₁ z₂ : PerfectClosure R p) :
    ∃ E : ℕ, (∃ x₁ : R, PerfectClosure.mk R p (E, x₁) = z₁) ∧
      (∃ x₂ : R, PerfectClosure.mk R p (E, x₂) = z₂) := by
  classical
  exact ⟨stageExponent R p {z₁, z₂},
    stageExponent_spec R p {z₁, z₂} z₁ (Finset.mem_insert_self z₁ {z₂}),
    stageExponent_spec R p {z₁, z₂} z₂
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂))⟩

end StageCover

section Witnesses

/-- Over `ZMod 2`, the perfection `PerfectClosure (ZMod 2) 2` is nontrivial. -/
theorem nontrivial_zmod_two : Nontrivial (PerfectClosure (ZMod 2) 2) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  infer_instance

/-- Over `ZMod 2`, the elements `mk (0, 0)` and `mk (1, 1)` of `PerfectClosure (ZMod 2) 2` admit a
common Frobenius stage exponent `E : ℕ`. -/
theorem exists_common_stage_zmod_two :
    ∃ E : ℕ, (∃ x₁ : ZMod 2,
        PerfectClosure.mk (ZMod 2) 2 (E, x₁) = PerfectClosure.mk (ZMod 2) 2 (0, 0)) ∧
      (∃ x₂ : ZMod 2,
        PerfectClosure.mk (ZMod 2) 2 (E, x₂) = PerfectClosure.mk (ZMod 2) 2 (1, 1)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact exists_common_stage_pair (ZMod 2) 2 _ _

end Witnesses

end PerfectClosure

namespace TauCeti.ColimitPerfection

section StageCover

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0)

/- Setting `priority := 50` keeps `instAlgebra` below `Ring.toIntAlgebra` (`100`) so `Algebra ℤ`
synthesizes `Ring.toIntAlgebra` and unifies with `AddCommGroup.toIntModule` at default
transparency. -/
/-- For a commutative ring `R` in which the prime `p` vanishes, the canonical `R`-algebra map
`TauCeti.ColimitPerfection.of R p hR` equips `TauCeti.ColimitPerfection R p hR` with its canonical
`R`-algebra structure. -/
noncomputable instance (priority := 50) instAlgebra :
    Algebra R (TauCeti.ColimitPerfection R p hR) :=
  (TauCeti.ColimitPerfection.of R p hR).toAlgebra

/-- For a commutative ring `R` in which the prime `p` vanishes,
`algebraMap R (TauCeti.ColimitPerfection R p hR)` coincides with
`TauCeti.ColimitPerfection.of R p hR`. -/
theorem algebraMap_eq_of :
    algebraMap R (TauCeti.ColimitPerfection R p hR) = TauCeti.ColimitPerfection.of R p hR :=
  rfl

/-- For a commutative ring `R` in which the prime `p` vanishes,
`algebraMap R (TauCeti.ColimitPerfection R p hR)` sends `x : R` to the zero-th Frobenius stage
element `TauCeti.ColimitPerfection.mk R p hR 0 x`. -/
theorem algebraMap_apply (x : R) :
    algebraMap R (TauCeti.ColimitPerfection R p hR) x =
      TauCeti.ColimitPerfection.mk R p hR 0 x := by
  rw [algebraMap_eq_of, mk_zero_eq_of]

/-- In `TauCeti.ColimitPerfection R p hR`, the image of the `n`-th Frobenius stage map is contained
in the image of the `(n + m)`-th Frobenius stage map. -/
theorem range_mk_subset_range_mk_add (n m : ℕ) :
    Set.range (mk R p hR n) ⊆ Set.range (mk R p hR (n + m)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨x ^ p ^ m, mk_add_apply_pow_pow n m x⟩

/-- The colimit perfection `TauCeti.ColimitPerfection R p hR` is nontrivial if and only if `R` is
nontrivial, with no reducedness hypothesis on `R`. -/
theorem nontrivial_iff : Nontrivial (TauCeti.ColimitPerfection R p hR) ↔ Nontrivial R := by
  refine ⟨fun _ ↦ (of R p hR).domain_nontrivial,
    fun _ ↦ ⟨⟨1, 0, fun h ↦ (one_ne_zero : (1 : R) ≠ 0) ?_⟩⟩⟩
  have h1 : of R p hR (1 : R) = 0 := by rwa [map_one]
  obtain ⟨k, hk⟩ := (of_eq_zero_iff (hA := hR) (x := (1 : R))).mp h1
  rwa [one_pow] at hk

/-- For any nontrivial commutative ring `R` in which the prime `p` vanishes,
`TauCeti.ColimitPerfection R p hR` is nontrivial (without requiring `IsReduced R`). -/
instance (priority := 90) instNontrivial [Nontrivial R] :
    Nontrivial (TauCeti.ColimitPerfection R p hR) :=
  (nontrivial_iff R p hR).mpr inferInstance

/-- The colimit perfection `TauCeti.ColimitPerfection R p hR` is a subsingleton if and only if `R`
is a subsingleton. -/
theorem subsingleton_iff :
    Subsingleton (TauCeti.ColimitPerfection R p hR) ↔ Subsingleton R := by
  rw [← not_nontrivial_iff_subsingleton, ← not_nontrivial_iff_subsingleton, nontrivial_iff]

/-- The colimit perfection of a subsingleton ring is a subsingleton. -/
instance (priority := 90) instSubsingleton [Subsingleton R] :
    Subsingleton (TauCeti.ColimitPerfection R p hR) :=
  (subsingleton_iff R p hR).mpr inferInstance

/-- Every finite subset `s` of `TauCeti.ColimitPerfection R p hR` is contained in the image of a
single finite Frobenius stage `TauCeti.ColimitPerfection.mk R p hR E`. -/
theorem exists_stage_cover (s : Finset (TauCeti.ColimitPerfection R p hR)) :
    ∃ E : ℕ, ∀ z ∈ s, ∃ x : R, mk R p hR E x = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hz ↦ False.elim (Finset.notMem_empty _ hz)⟩
  | insert w s _ ih =>
    obtain ⟨E₁, hE₁⟩ := ih
    obtain ⟨E₂, x₂, rfl⟩ := exists_eq_mk w
    refine ⟨E₁ + E₂, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzs
    · rw [Nat.add_comm E₁ E₂]
      exact ⟨x₂ ^ p ^ E₁, mk_add_apply_pow_pow E₂ E₁ x₂⟩
    · obtain ⟨x₁, rfl⟩ := hE₁ z hzs
      exact ⟨x₁ ^ p ^ E₂, mk_add_apply_pow_pow E₁ E₂ x₁⟩

/-- Every finite family `z : ι → TauCeti.ColimitPerfection R p hR` admits a common Frobenius stage
exponent `E : ℕ` and lifts `x : ι → R` with `TauCeti.ColimitPerfection.mk R p hR E (x i) = z i`
for all `i`. -/
theorem exists_stage_family {ι : Type*} [Finite ι]
    (z : ι → TauCeti.ColimitPerfection R p hR) :
    ∃ (E : ℕ) (x : ι → R), ∀ i : ι, mk R p hR E (x i) = z i := by
  cases nonempty_fintype ι
  classical
  obtain ⟨E, hE⟩ := exists_stage_cover R p hR (Finset.univ.image z)
  choose x hx using fun i : ι ↦ hE (z i) (Finset.mem_image_of_mem z (Finset.mem_univ i))
  exact ⟨E, x, hx⟩

/-- A chosen Frobenius stage exponent `E : ℕ` covering a finite subset `s` of
`TauCeti.ColimitPerfection R p hR`. -/
noncomputable def stageExponent (s : Finset (TauCeti.ColimitPerfection R p hR)) : ℕ :=
  (exists_stage_cover R p hR s).choose

/-- Explicit unfolding equation for `TauCeti.ColimitPerfection.stageExponent`. -/
theorem stageExponent_def (s : Finset (TauCeti.ColimitPerfection R p hR)) :
    stageExponent R p hR s = (exists_stage_cover R p hR s).choose :=
  rfl

/-- Every element of a finite subset `s` of `TauCeti.ColimitPerfection R p hR` lies in the image
of the Frobenius stage `TauCeti.ColimitPerfection.stageExponent R p hR s`. -/
theorem stageExponent_spec (s : Finset (TauCeti.ColimitPerfection R p hR)) :
    ∀ z ∈ s, ∃ x : R, mk R p hR (stageExponent R p hR s) x = z :=
  (exists_stage_cover R p hR s).choose_spec

/-- Any two elements `z₁, z₂` of `TauCeti.ColimitPerfection R p hR` admit a common Frobenius stage
exponent `E : ℕ`. -/
theorem exists_common_stage_pair (z₁ z₂ : TauCeti.ColimitPerfection R p hR) :
    ∃ E : ℕ, (∃ x₁ : R, mk R p hR E x₁ = z₁) ∧ (∃ x₂ : R, mk R p hR E x₂ = z₂) := by
  obtain ⟨E, x₁, x₂, rfl, rfl⟩ := exists_eq_mk₂ z₁ z₂
  exact ⟨E, ⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩

end StageCover

section PerfectClosure

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (hR : (p : R) = 0)

/-- When `R` has prime characteristic `p`, `TauCeti.ColimitPerfection R p hR` also has
characteristic `p`. -/
instance instCharP : CharP (TauCeti.ColimitPerfection R p hR) p where
  cast_eq_zero_iff m := by
    rw [← (ringEquivPerfectClosure R p hR).injective.eq_iff, map_natCast, map_zero,
      CharP.cast_eq_zero_iff (PerfectClosure R p) p]

/-- When `R` has prime characteristic `p`, `TauCeti.ColimitPerfection R p hR` is unconditionally
nontrivial (without requiring `IsReduced R` or a separate `Nontrivial R` assumption). -/
instance (priority := 80) instNontrivialOfCharP :
    Nontrivial (TauCeti.ColimitPerfection R p hR) := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  infer_instance

/-- For a commutative ring `R` of prime characteristic `p`, the canonical `R`-algebra equivalence
between `TauCeti.ColimitPerfection R p hR` and Mathlib's `PerfectClosure R p`. -/
noncomputable def algEquivPerfectClosure :
    TauCeti.ColimitPerfection R p hR ≃ₐ[R] PerfectClosure R p :=
  AlgEquiv.ofCommutes (ringEquivPerfectClosure R p hR) (ringEquivPerfectClosure_of R p hR)

/-- Explicit ring-equivalence projection of `TauCeti.ColimitPerfection.algEquivPerfectClosure`. -/
@[simp]
theorem toRingEquiv_algEquivPerfectClosure :
    (algEquivPerfectClosure R p hR : TauCeti.ColimitPerfection R p hR ≃+* PerfectClosure R p) =
      ringEquivPerfectClosure R p hR :=
  rfl

/-- Applying `TauCeti.ColimitPerfection.algEquivPerfectClosure` agrees with
`TauCeti.ColimitPerfection.ringEquivPerfectClosure`. -/
theorem algEquivPerfectClosure_apply (z : TauCeti.ColimitPerfection R p hR) :
    algEquivPerfectClosure R p hR z = ringEquivPerfectClosure R p hR z :=
  rfl

/-- `TauCeti.ColimitPerfection.algEquivPerfectClosure` intertwines `of R p hR` with
`PerfectClosure.of R p`. -/
@[simp]
theorem algEquivPerfectClosure_of (x : R) :
    algEquivPerfectClosure R p hR (of R p hR x) = PerfectClosure.of R p x :=
  ringEquivPerfectClosure_of R p hR x

/-- `TauCeti.ColimitPerfection.ringEquivPerfectClosure` sends the `n`-th stage class
`mk R p hR n x` to `PerfectClosure.mk R p (n, x)`. -/
@[simp]
theorem ringEquivPerfectClosure_mk (n : ℕ) (x : R) :
    ringEquivPerfectClosure R p hR (mk R p hR n x) = PerfectClosure.mk R p (n, x) := by
  apply (injective_frobenius (PerfectClosure R p) p).iterate n
  rw [iterate_frobenius, PerfectClosure.iterate_frobenius_mk,
    ← map_pow, mk_pow_pow, ringEquivPerfectClosure_of]

/-- `TauCeti.ColimitPerfection.algEquivPerfectClosure` sends the `n`-th stage class
`mk R p hR n x` to `PerfectClosure.mk R p (n, x)`. -/
@[simp]
theorem algEquivPerfectClosure_mk (n : ℕ) (x : R) :
    algEquivPerfectClosure R p hR (mk R p hR n x) = PerfectClosure.mk R p (n, x) :=
  ringEquivPerfectClosure_mk R p hR n x

/-- The inverse of `TauCeti.ColimitPerfection.algEquivPerfectClosure` sends
`PerfectClosure.mk R p (n, x)` to `mk R p hR n x`. -/
@[simp]
theorem algEquivPerfectClosure_symm_mk (n : ℕ) (x : R) :
    (algEquivPerfectClosure R p hR).symm (PerfectClosure.mk R p (n, x)) = mk R p hR n x :=
  (algEquivPerfectClosure R p hR).symm_apply_eq.mpr (algEquivPerfectClosure_mk R p hR n x).symm

end PerfectClosure

section Witnesses

/-- Over `ZMod 2`, the colimit perfection is nontrivial. -/
theorem nontrivial_zmod_two :
    Nontrivial (TauCeti.ColimitPerfection (ZMod 2) 2 (CharP.cast_eq_zero (ZMod 2) 2)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  infer_instance

/-- Over `ZMod 2`, the elements `mk 0 0` and `mk 1 1` of the colimit perfection admit a common
Frobenius stage exponent `E : ℕ`. -/
theorem exists_common_stage_zmod_two :
    ∃ E : ℕ,
      (∃ x₁ : ZMod 2,
        mk (ZMod 2) 2 (CharP.cast_eq_zero (ZMod 2) 2) E x₁ =
          mk (ZMod 2) 2 (CharP.cast_eq_zero (ZMod 2) 2) 0 0) ∧
      (∃ x₂ : ZMod 2,
        mk (ZMod 2) 2 (CharP.cast_eq_zero (ZMod 2) 2) E x₂ =
          mk (ZMod 2) 2 (CharP.cast_eq_zero (ZMod 2) 2) 1 1) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact exists_common_stage_pair (ZMod 2) 2 (CharP.cast_eq_zero (ZMod 2) 2) _ _

end Witnesses

end TauCeti.ColimitPerfection
