module

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.LinearAlgebra.Projectivization.Spread

import PaperLib.FieldTheory.Galois.MooreMatrix

/-!
# Lunardon's Cyclic Frobenius-Shift Representation, Galois Descent, and Desarguesian Spreads

Lunardon's cyclic semilinear representation of $\mathrm{PG}(rn - 1, \mathbb{F}_q) \subset
\mathrm{PG}(rn - 1, \mathbb{F}_{q^n})$, Galois descent, Desarguesian spreads, and the cyclic
$\sigma$-orbit linear dependence lemma.

## Main declarations

* `Projectivization.qFrob`, `Projectivization.cyclicShift`, `Projectivization.finEquivCyclicSpace`,
  `Projectivization.coordEmbed`, `Projectivization.coordProj`, `Projectivization.coordSubspace`.
* `Projectivization.fixedSubspace`, `Projectivization.fixedSubspaceOne`,
  `Projectivization.cyclicEmbed`, `Projectivization.cyclicLift`,
  `Projectivization.span_inf_fixedSubspace_eq`, `Projectivization.finrank_inf_fixedSubspace_eq`,
  `Projectivization.finrank_span_cyclicEmbed_eq`.
* `Projectivization.spreadSpace`, `Projectivization.spreadElement`,
  `Projectivization.desarguesianSpread`, `Projectivization.isSpread_desarguesianSpread`,
  `Projectivization.finrank_spreadSpace_inf_span_cyclicEmbed`,
  `Projectivization.finrank_spreadSpace_inf_span_cyclicEmbed_inf_complZero`.
* `Projectivization.cyclicOrbitSpan`, `Projectivization.linearIndependent_cyclicShift_orbit`,
  `Projectivization.span_cyclicShift_orbit_eq`, `Projectivization.cyclicOrbit_component_mem_span`,
  `Projectivization.cyclicOrbit_component_mem_span_of_exists_zero`.

## References

* Wei Tang, Yue Zhou, *Equivalence and automorphism groups of two families of maximum scattered
  linear sets*, arXiv:2212.13037 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Projectivization

/-! ### 1. Relative $q$-Frobenius Automorphism and Cyclic Frobenius-Shift -/

section QFrob
variable (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]

/-- The relative $q$-power Frobenius automorphism `E ≃ₐ[F] E` sending $x \mapsto x^{|F|}$. -/
noncomputable def qFrob : E ≃ₐ[F] E :=
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  FiniteField.frobeniusAlgEquivOfAlgebraic F E

theorem qFrob_def : qFrob F E =
    let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
    let _ : Fintype F := Fintype.ofFinite F
    FiniteField.frobeniusAlgEquivOfAlgebraic F E := rfl

@[simp, grind =] theorem qFrob_apply (x : E) : qFrob F E x = x ^ Nat.card F := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  change FiniteField.frobeniusAlgEquivOfAlgebraic F E x = x ^ Nat.card F
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]

@[simp, grind =] theorem qFrob_iterate_apply (d : ℕ) (x : E) :
    (qFrob F E)^[d] x = x ^ Nat.card F ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Function.iterate_succ_apply', ih, qFrob_apply, ← pow_mul, ← pow_succ]

@[simp] theorem qFrob_pow_apply (d : ℕ) (x : E) : ((qFrob F E) ^ d) x = x ^ Nat.card F ^ d := by
  rw [AlgEquiv.coe_pow, qFrob_iterate_apply]

/-- The order of `qFrob F E` in `E ≃ₐ[F] E` equals `Module.finrank F E`. -/
theorem orderOf_qFrob : orderOf (qFrob F E) = Module.finrank F E := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  exact FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F E

@[simp] theorem qFrob_iterate_finrank : (qFrob F E)^[Module.finrank F E] = id := by
  funext x
  have hpow : (qFrob F E) ^ Module.finrank F E = 1 := by
    rw [← orderOf_qFrob F E, pow_orderOf_eq_one]
  simpa [AlgEquiv.coe_pow] using DFunLike.congr_fun hpow x

/-- Applying `qFrob F E` `Module.finrank F E` times is the identity on `E`. -/
theorem qFrob_iterate_finrank_apply (x : E) : (qFrob F E)^[Module.finrank F E] x = x :=
  congrFun (qFrob_iterate_finrank F E) x

/-- Inverse ring homomorphism pair for `qFrob F E` and its inverse. -/
instance instRingHomInvPairQFrob :
    RingHomInvPair (qFrob F E).toRingHom (qFrob F E).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (qFrob F E).toRingEquiv

/-- Inverse ring homomorphism pair for `(qFrob F E).symm` and `qFrob F E`. -/
instance instRingHomInvPairQFrobSymm :
    RingHomInvPair (qFrob F E).symm.toRingHom (qFrob F E).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (qFrob F E).toRingEquiv

/-- Membership in `IntermediateField.frobeniusPow F E d` is equivalent to being fixed by
`(qFrob F E)^[d]`. -/
theorem mem_frobeniusPow_iff_qFrob_iterate [Finite F] {d : ℕ} {x : E} :
    x ∈ IntermediateField.frobeniusPow F E d ↔ (qFrob F E)^[d] x = x := by
  rw [IntermediateField.mem_frobeniusPow, qFrob_iterate_apply]

private lemma qFrob_iterate_eq_zero_iff (k : ℕ) {x : E} : (qFrob F E)^[k] x = 0 ↔ x = 0 := by
  rw [← AlgEquiv.coe_pow, map_eq_zero_iff _ ((qFrob F E) ^ k).injective]

end QFrob

section CoordinateDecomposition
variable (E ι : Type*) [Field E] (n : ℕ)

/-- Bridge equivalence `(Fin n → (ι → E)) ≃ₗ[E] (ZMod n → (ι → E))` via `ZMod.finEquiv`. -/
def finEquivCyclicSpace [NeZero n] : (Fin n → (ι → E)) ≃ₗ[E] (ZMod n → (ι → E)) :=
  LinearEquiv.piCongrLeft' E (fun _ ↦ ι → E) (ZMod.finEquiv n).toEquiv

@[simp, grind =] theorem finEquivCyclicSpace_apply [NeZero n] (v : Fin n → (ι → E)) (i : ZMod n) :
    finEquivCyclicSpace E ι n v i = v ((ZMod.finEquiv n).symm i) := rfl

@[simp, grind =] theorem finEquivCyclicSpace_symm_apply [NeZero n] (v : ZMod n → (ι → E))
    (i : Fin n) : (finEquivCyclicSpace E ι n).symm v i = v (ZMod.finEquiv n i) := by
  simp [finEquivCyclicSpace]

/-- Coordinatewise `E`-linear embedding `coordEmbed i` into block $i$ (`Pi.single i`). -/
def coordEmbed (i : ZMod n) : (ι → E) →ₗ[E] (ZMod n → (ι → E)) :=
  LinearMap.single E (fun _ : ZMod n ↦ ι → E) i

theorem coordEmbed_def (i : ZMod n) :
    coordEmbed E ι n i = LinearMap.single E (fun _ : ZMod n ↦ ι → E) i := rfl

@[simp, grind =] theorem coordEmbed_apply (i : ZMod n) (x : ι → E) :
    coordEmbed E ι n i x = Pi.single i x := rfl

theorem coordEmbed_injective (i : ZMod n) : Function.Injective (coordEmbed E ι n i) :=
  Pi.single_injective (M := fun _ : ZMod n ↦ ι → E) i

/-- Coordinatewise `E`-linear projection `coordProj i` onto block $i$. -/
def coordProj (i : ZMod n) : (ZMod n → (ι → E)) →ₗ[E] (ι → E) := LinearMap.proj i

theorem coordProj_def (i : ZMod n) : coordProj E ι n i = LinearMap.proj i := rfl

@[simp, grind =] theorem coordProj_apply (i : ZMod n) (v : ZMod n → (ι → E)) :
    coordProj E ι n i v = v i := rfl

theorem coordProj_coordEmbed_self (i : ZMod n) (x : ι → E) :
    coordProj E ι n i (coordEmbed E ι n i x) = x := by simp

theorem coordProj_coordEmbed_of_ne {i k : ZMod n} (h : k ≠ i) (x : ι → E) :
    coordProj E ι n k (coordEmbed E ι n i x) = 0 := by simp [h]

/-- Every vector decomposes as the sum of its embedded coordinate blocks. -/
theorem sum_coordEmbed_coordProj [NeZero n] (v : ZMod n → (ι → E)) :
    ∑ i : ZMod n, coordEmbed E ι n i (v i) = v := by
  funext k j; rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [hik.symm]
  · intro h; exact (h (Finset.mem_univ k)).elim

/-- The $i$-th coordinate block $V_i \le (\mathrm{ZMod}\, n \to (\iota \to E))$. -/
def coordSubspace (i : ZMod n) : Submodule E (ZMod n → (ι → E)) :=
  LinearMap.range (coordEmbed E ι n i)

theorem coordSubspace_def (i : ZMod n) :
    coordSubspace E ι n i = LinearMap.range (coordEmbed E ι n i) := rfl

@[simp, grind =] theorem mem_coordSubspace_iff (i : ZMod n) (v : ZMod n → (ι → E)) :
    v ∈ coordSubspace E ι n i ↔ ∀ k : ZMod n, k ≠ i → v k = 0 := by
  refine ⟨fun ⟨x, hx⟩ k hk ↦ by rw [← hx]; simp [hk], fun hv ↦ ⟨v i, ?_⟩⟩
  funext k; by_cases hki : k = i
  · subst hki; simp
  · simp [hki, hv k hki]

theorem iSup_coordSubspace_eq_top [NeZero n] : ⨆ i : ZMod n, coordSubspace E ι n i = ⊤ := by
  rw [eq_top_iff]; intro v _; rw [← sum_coordEmbed_coordProj E ι n v]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨v i, rfl⟩

theorem iSupIndep_coordSubspace : iSupIndep (coordSubspace E ι n) := by
  rw [iSupIndep_def]; intro i; rw [Submodule.disjoint_def]; intro v hvi hvne
  have hzero : v i = 0 := (iSup₂_le fun j (hji : j ≠ i) x hxj ↦
      (mem_coordSubspace_iff E ι n j x).mp hxj i hji.symm :
      (⨆ j ≠ i, coordSubspace E ι n j) ≤ LinearMap.ker (coordProj E ι n i)) hvne
  funext k; by_cases hki : k = i
  · subst hki; exact hzero
  · exact (mem_coordSubspace_iff E ι n i v).mp hvi k hki

theorem finrank_coordSubspace [Fintype ι] (i : ZMod n) :
    Module.finrank E (coordSubspace E ι n i) = Fintype.card ι := by
  rw [coordSubspace_def, LinearMap.finrank_range_of_inj (coordEmbed_injective E ι n i),
    Module.finrank_pi]

theorem mem_iSup_coordSubspace_ne_zero_iff [NeZero n] (v : ZMod n → (ι → E)) :
    v ∈ (⨆ (i : ZMod n) (_ : i ≠ 0), coordSubspace E ι n i) ↔ v 0 = 0 := by
  refine ⟨fun hv ↦ (iSup₂_le fun i (hi0 : i ≠ 0) x hxi ↦
      (mem_coordSubspace_iff E ι n i x).mp hxi 0 hi0.symm :
      (⨆ (i : ZMod n) (_ : i ≠ 0), coordSubspace E ι n i) ≤
        LinearMap.ker (coordProj E ι n 0)) hv, fun hv0 ↦ ?_⟩
  have h0 := sum_coordEmbed_coordProj E ι n v
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n)), hv0, map_zero, zero_add] at h0
  rw [← h0]; exact Submodule.sum_mem _ fun i hi ↦ Submodule.mem_iSup_of_mem i
    (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hi) ⟨v i, rfl⟩)

end CoordinateDecomposition

section CyclicShift
variable (F E ι : Type*) [Field F] [Field E] [Algebra F E] [Finite E] (n : ℕ)

/-- Lunardon's cyclic Frobenius-shift semilinear equivalence on `ZMod n → (ι → E)`. -/
noncomputable def cyclicShift :
    (ZMod n → (ι → E)) ≃ₛₗ[(qFrob F E).toRingHom] (ZMod n → (ι → E)) where
  toFun v i j := qFrob F E (v (i - 1) j)
  invFun v i j := (qFrob F E).symm (v (i + 1) j)
  left_inv v := by funext i j; dsimp only; rw [add_sub_cancel_right, (qFrob F E).symm_apply_apply]
  right_inv v := by funext i j; dsimp only; rw [sub_add_cancel, (qFrob F E).apply_symm_apply]
  map_add' v w := by funext i j; exact map_add (qFrob F E) _ _
  map_smul' c v := by funext i j; exact map_mul (qFrob F E) c (v (i - 1) j)

theorem cyclicShift_def (v : ZMod n → (ι → E)) :
    cyclicShift F E ι n v = fun i j ↦ qFrob F E (v (i - 1) j) := rfl

@[simp, grind =] theorem cyclicShift_apply (v : ZMod n → (ι → E)) (i : ZMod n) (j : ι) :
    cyclicShift F E ι n v i j = qFrob F E (v (i - 1) j) := rfl

@[simp, grind =] theorem cyclicShift_symm_apply (v : ZMod n → (ι → E)) (i : ZMod n) (j : ι) :
    (cyclicShift F E ι n).symm v i j = (qFrob F E).symm (v (i + 1) j) := rfl

@[simp, grind =] theorem cyclicShift_iterate_apply (k : ℕ) (v : ZMod n → (ι → E))
    (i : ZMod n) (j : ι) : (cyclicShift F E ι n)^[k] v i j = (qFrob F E)^[k] (v (i - k) j) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', cyclicShift_apply, ih (i - 1), Function.iterate_succ_apply',
      Nat.cast_succ, sub_sub, add_comm (1 : ZMod n)]

theorem cyclicShift_iterate_smul (k : ℕ) (c : E) (v : ZMod n → (ι → E)) :
    (cyclicShift F E ι n)^[k] (c • v) = (qFrob F E)^[k] c • (cyclicShift F E ι n)^[k] v := by
  funext i j
  simp only [cyclicShift_iterate_apply, Pi.smul_apply, smul_eq_mul, ← AlgEquiv.coe_pow, map_mul]

theorem cyclicShift_iterate_add (k : ℕ) (v w : ZMod n → (ι → E)) :
    (cyclicShift F E ι n)^[k] (v + w) =
      (cyclicShift F E ι n)^[k] v + (cyclicShift F E ι n)^[k] w := by
  funext i j; simp only [cyclicShift_iterate_apply, Pi.add_apply, ← AlgEquiv.coe_pow, map_add]

@[simp] theorem cyclicShift_iterate_zero (k : ℕ) :
    (cyclicShift F E ι n)^[k] (0 : ZMod n → (ι → E)) = 0 := by
  funext i j; simp only [cyclicShift_iterate_apply, Pi.zero_apply, ← AlgEquiv.coe_pow, map_zero]

theorem cyclicShift_iterate_sum {α : Type*} (s : Finset α) (k : ℕ) (f : α → ZMod n → (ι → E)) :
    (cyclicShift F E ι n)^[k] (∑ a ∈ s, f a) = ∑ a ∈ s, (cyclicShift F E ι n)^[k] (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, cyclicShift_iterate_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, cyclicShift_iterate_add, ih, Finset.sum_insert ha]

@[simp] theorem cyclicShift_iterate_eq_id (hn : Module.finrank F E = n) (v : ZMod n → (ι → E)) :
    (cyclicShift F E ι n)^[n] v = v := by
  funext i j
  rw [cyclicShift_iterate_apply, ZMod.natCast_self, sub_zero, ← hn, qFrob_iterate_finrank_apply]

@[grind =] theorem cyclicShift_coordEmbed (i : ZMod n) (x : ι → E) :
    cyclicShift F E ι n (coordEmbed E ι n i x) =
      coordEmbed E ι n (i + 1) (fun j ↦ qFrob F E (x j)) := by
  funext k j; rw [cyclicShift_apply, coordEmbed_apply, coordEmbed_apply]
  by_cases hk : k = i + 1
  · subst hk; simp
  · rw [Pi.single_eq_of_ne (fun h ↦ hk (eq_add_of_sub_eq h)), Pi.single_eq_of_ne hk,
      Pi.zero_apply, map_zero]

@[grind =] theorem cyclicShift_iterate_coordEmbed (k : ℕ) (i : ZMod n) (x : ι → E) :
    (cyclicShift F E ι n)^[k] (coordEmbed E ι n i x) =
      coordEmbed E ι n (i + k) (fun j ↦ (qFrob F E)^[k] (x j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, cyclicShift_coordEmbed, Nat.cast_succ, add_assoc]
    congr 1; funext j; rw [Function.iterate_succ_apply']

/-- `cyclicShift` maps `coordSubspace i` onto `coordSubspace (i + 1)`. -/
theorem map_coordSubspace_cyclicShift (i : ZMod n) :
    (coordSubspace E ι n i).map (cyclicShift F E ι n).toLinearMap =
      coordSubspace E ι n (i + 1) := by
  ext v; simp only [Submodule.mem_map, mem_coordSubspace_iff]
  refine ⟨fun ⟨w, hw, hwv⟩ k hk ↦ ?_, fun hv ↦ ⟨(cyclicShift F E ι n).symm v, fun k hk ↦ ?_,
    (cyclicShift F E ι n).apply_symm_apply v⟩⟩
  · subst hwv; funext j
    rw [LinearEquiv.coe_toLinearMap, cyclicShift_apply,
      hw (k - 1) (fun h ↦ hk (eq_add_of_sub_eq h)), Pi.zero_apply, map_zero]
  · funext j
    rw [cyclicShift_symm_apply, hv (k + 1) (fun h ↦ hk (add_right_cancel h)),
      Pi.zero_apply, map_zero]

private lemma cyclicShift_mem_span {S : Set (ZMod n → (ι → E))}
    (hS : ∀ x ∈ S, cyclicShift F E ι n x ∈ Submodule.span E S)
    {w : ZMod n → (ι → E)} (hw : w ∈ Submodule.span E S) :
    cyclicShift F E ι n w ∈ Submodule.span E S :=
  Submodule.span_induction hS (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun _ _ _ hx ↦ by rw [(cyclicShift F E ι n).map_smulₛₗ]; exact Submodule.smul_mem _ _ hx) hw

end CyclicShift

/-! ### 2. Fixed Subgeometries and Lunardon's Galois Descent Lemma -/

section FixedSubspaceAndDescent
variable (F E ι : Type*) [Field F] [Field E] [Algebra F E] [Finite E] (n : ℕ)

/-- The $K_d$-subspace $\mathrm{Fix}(\sigma^d)$ over
$K_d = \mathrm{IntermediateField.frobeniusPow}\, F\, E\, d$. -/
noncomputable def fixedSubspace [Finite F] (d : ℕ) :
    Submodule (IntermediateField.frobeniusPow F E d) (ZMod n → (ι → E)) where
  carrier := {v | (cyclicShift F E ι n)^[d] v = v}
  add_mem' {v w} hv hw := by
    change (cyclicShift F E ι n)^[d] (v + w) = v + w; rw [cyclicShift_iterate_add, hv, hw]
  zero_mem' := cyclicShift_iterate_zero F E ι n d
  smul_mem' c v hv := by
    change (cyclicShift F E ι n)^[d] ((c : E) • v) = (c : E) • v
    rw [cyclicShift_iterate_smul, (mem_frobeniusPow_iff_qFrob_iterate F E).mp c.property, hv]

@[simp, grind =] theorem mem_fixedSubspace_iff [Finite F] (d : ℕ) (v : ZMod n → (ι → E)) :
    v ∈ fixedSubspace F E ι n d ↔ (cyclicShift F E ι n)^[d] v = v := Iff.rfl

theorem fixedSubspace_def [Finite F] (d : ℕ) :
    (fixedSubspace F E ι n d : Set (ZMod n → (ι → E))) = {v | (cyclicShift F E ι n)^[d] v = v} :=
  rfl

theorem fixedSubspace_one_apply [Finite F] [NeZero n]
    {v : ZMod n → (ι → E)} (hv : v ∈ fixedSubspace F E ι n 1) (i : ZMod n) (j : ι) :
    v i j = (qFrob F E)^[i.val] (v 0 j) := by
  have hstep : ∀ k : ℕ, v (k : ZMod n) j = (qFrob F E)^[k] (v 0 j) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (cyclicShift F E ι n) v ((k + 1 : ℕ) : ZMod n) j = v ((k + 1 : ℕ) : ZMod n) j := by
        simpa [Function.iterate_one] using congrFun (congrFun hv ((k + 1 : ℕ) : ZMod n)) j
      rw [← h1, cyclicShift_apply, Nat.cast_succ, add_sub_cancel_right, ih,
        Function.iterate_succ_apply']
  simpa [ZMod.natCast_zmod_val] using hstep i.val

/-- The $F$-subspace $\mathrm{Fix}(\sigma)$ viewed directly over the base field $F$. -/
noncomputable def fixedSubspaceOne : Submodule F (ZMod n → (ι → E)) where
  carrier := {v | cyclicShift F E ι n v = v}
  add_mem' {v w} hv hw := by change cyclicShift F E ι n (v + w) = v + w; rw [map_add, hv, hw]
  zero_mem' := map_zero _
  smul_mem' c v hv := by
    change cyclicShift F E ι n (c • v) = c • v; funext i j
    rw [cyclicShift_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes]
    exact congrArg (algebraMap F E c * ·) (congrFun (congrFun hv i) j)

@[simp, grind =] theorem mem_fixedSubspaceOne_iff (v : ZMod n → (ι → E)) :
    v ∈ fixedSubspaceOne F E ι n ↔ cyclicShift F E ι n v = v := Iff.rfl

theorem coe_fixedSubspaceOne_eq_fixedSubspace [Finite F] :
    (fixedSubspaceOne F E ι n : Set (ZMod n → (ι → E))) =
      (fixedSubspace F E ι n 1 : Set (ZMod n → (ι → E))) := by ext v; simp

/-- Lunardon's canonical $F$-linear equivalence `(ι → E) ≃ₗ[F] fixedSubspaceOne`. -/
noncomputable def cyclicEmbed [NeZero n] (hn : Module.finrank F E = n) :
    (ι → E) ≃ₗ[F] fixedSubspaceOne F E ι n where
  toFun x := ⟨fun i j ↦ (qFrob F E)^[i.val] (x j), by
    rw [mem_fixedSubspaceOne_iff]; funext i j; rw [cyclicShift_apply]
    have hmod : ((i - 1).val + 1) % n = i.val := by
      have := congrArg ZMod.val (show (((i - 1).val + 1 : ℕ) : ZMod n) = i by simp)
      rwa [ZMod.val_natCast] at this
    have hper : ∀ q r : ℕ, (qFrob F E)^[n * q + r] (x j) = (qFrob F E)^[r] (x j) := fun q r ↦ by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, add_right_comm, Function.iterate_add_apply, ← hn,
          qFrob_iterate_finrank_apply, hn, ih]
    rw [← Function.iterate_succ_apply' (qFrob F E) (i - 1).val (x j), Nat.succ_eq_add_one,
      ← Nat.div_add_mod ((i - 1).val + 1) n, hper, hmod]⟩
  invFun v := v.val 0
  left_inv x := by funext j; simp [ZMod.val_zero]
  right_inv v := by
    let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
    apply Subtype.ext; funext i j
    exact (fixedSubspace_one_apply F E ι n
      (by rw [mem_fixedSubspace_iff, Function.iterate_one]; exact v.property) i j).symm
  map_add' x y := by
    apply Subtype.ext; funext i j
    change (qFrob F E)^[i.val] (x j + y j) = (qFrob F E)^[i.val] (x j) + (qFrob F E)^[i.val] (y j)
    rw [← AlgEquiv.coe_pow, map_add, AlgEquiv.coe_pow]
  map_smul' c x := by
    apply Subtype.ext; funext i j
    change (qFrob F E)^[i.val] (c • x j) = c • (qFrob F E)^[i.val] (x j)
    rw [Algebra.smul_def, Algebra.smul_def, ← AlgEquiv.coe_pow, map_mul, AlgEquiv.commutes,
      AlgEquiv.coe_pow]

@[simp, grind =] theorem cyclicEmbed_apply [NeZero n] (hn : Module.finrank F E = n) (x : ι → E)
    (i : ZMod n) (j : ι) :
    (cyclicEmbed F E ι n hn x : ZMod n → (ι → E)) i j = (qFrob F E)^[i.val] (x j) := rfl

@[simp, grind =] theorem cyclicEmbed_symm_apply [NeZero n] (hn : Module.finrank F E = n)
    (v : fixedSubspaceOne F E ι n) : (cyclicEmbed F E ι n hn).symm v = v.val 0 := rfl

/-- The ambient lift of an $F$-subspace $U \le (\iota \to E)$ via `cyclicEmbed`. -/
noncomputable def cyclicLift [NeZero n] (hn : Module.finrank F E = n) (U : Submodule F (ι → E)) :
    Submodule F (ZMod n → (ι → E)) :=
  U.map ((fixedSubspaceOne F E ι n).subtype.comp (cyclicEmbed F E ι n hn).toLinearMap)

@[simp, grind =] theorem mem_cyclicLift_iff [NeZero n] (hn : Module.finrank F E = n)
    (U : Submodule F (ι → E)) (v : ZMod n → (ι → E)) :
    v ∈ cyclicLift F E ι n hn U ↔
      ∃ u ∈ U, (cyclicEmbed F E ι n hn u : ZMod n → (ι → E)) = v := Iff.rfl

theorem cyclicLift_le_fixedSubspaceOne [NeZero n] (hn : Module.finrank F E = n)
    (U : Submodule F (ι → E)) : cyclicLift F E ι n hn U ≤ fixedSubspaceOne F E ι n := by
  rintro _ ⟨u, _, rfl⟩; exact (cyclicEmbed F E ι n hn u).property

theorem finrank_cyclicLift [NeZero n] (hn : Module.finrank F E = n) (U : Submodule F (ι → E)) :
    Module.finrank F (cyclicLift F E ι n hn U) = Module.finrank F U :=
  (Submodule.equivMapOfInjective _
    (Subtype.val_injective.comp (cyclicEmbed F E ι n hn).injective) U).finrank_eq.symm

/-- `K_d`-linearly independent vectors in `fixedSubspace d` remain $E$-linearly independent. -/
theorem linearIndependent_over_ext_of_mem_fixedSubspace [Finite F] {d : ℕ}
    {α : Type*} {v : α → ZMod n → (ι → E)}
    (hfix : ∀ a, v a ∈ fixedSubspace F E ι n d)
    (hli : LinearIndependent (IntermediateField.frobeniusPow F E d) v) :
    LinearIndependent E v := by
  classical
  set Kd := IntermediateField.frobeniusPow F E d
  rw [linearIndependent_iff']; intro s g hsum; by_contra hne; push Not at hne
  have hex : ∃ m, ∃ (s' : Finset α) (g' : α → E), s'.card = m ∧
      (∑ a ∈ s', g' a • v a) = 0 ∧ ∃ a ∈ s', g' a ≠ 0 := ⟨s.card, s, g, rfl, hsum, hne⟩
  set m₀ := Nat.find hex with hm₀_def
  obtain ⟨s₀, g₀, hcard₀, hsum₀, a₀, ha₀, hg₀⟩ := Nat.find_spec hex
  let g₁ : α → E := fun a ↦ (g₀ a₀)⁻¹ * g₀ a
  have hg₁_a₀ : g₁ a₀ = 1 := inv_mul_cancel₀ hg₀
  have hsum₁ : ∑ a ∈ s₀, g₁ a • v a = 0 := by
    calc ∑ a ∈ s₀, g₁ a • v a
      _ = (g₀ a₀)⁻¹ • ∑ a ∈ s₀, g₀ a • v a := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by simp [g₁, mul_smul]
      _ = 0 := by rw [hsum₀, smul_zero]
  have hsum_shift : ∑ a ∈ s₀, (qFrob F E)^[d] (g₁ a) • v a = 0 := by
    have h0 := congrArg ((cyclicShift F E ι n)^[d]) hsum₁
    rw [cyclicShift_iterate_zero, cyclicShift_iterate_sum] at h0
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).symm.trans h0
    rw [cyclicShift_iterate_smul, (mem_fixedSubspace_iff F E ι n d _).mp (hfix a)]
  let g₂ : α → E := fun a ↦ (qFrob F E)^[d] (g₁ a) - g₁ a
  have hsum₂ : ∑ a ∈ s₀.erase a₀, g₂ a • v a = 0 := by
    have hsub : ∑ a ∈ s₀, g₂ a • v a = 0 := by
      simp only [g₂, sub_smul, Finset.sum_sub_distrib, hsum_shift, hsum₁, sub_self]
    rw [← Finset.add_sum_erase _ _ ha₀] at hsub; simpa [g₂, hg₁_a₀] using hsub
  have hg₂_zero : ∀ a ∈ s₀, (qFrob F E)^[d] (g₁ a) = g₁ a := fun a ha ↦ by
    by_cases haa₀ : a = a₀
    · subst haa₀; simp [hg₁_a₀]
    · by_contra hdiff
      have hle : m₀ ≤ (s₀.erase a₀).card := Nat.find_min' hex
        ⟨s₀.erase a₀, g₂, rfl, hsum₂, a, Finset.mem_erase.mpr ⟨haa₀, ha⟩, sub_ne_zero.mpr hdiff⟩
      have hlt : (s₀.erase a₀).card < m₀ := by
        rw [hm₀_def, ← hcard₀]; exact Finset.card_erase_lt_of_mem ha₀
      omega
  let c : α → Kd := fun a ↦
    if ha : a ∈ s₀ then ⟨g₁ a, (mem_frobeniusPow_iff_qFrob_iterate F E).mpr (hg₂_zero a ha)⟩ else 0
  have hsum_Kd : ∑ a ∈ s₀, c a • v a = 0 := by
    rw [← hsum₁]; refine Finset.sum_congr rfl fun a ha ↦ ?_; simp only [c, ha, dite_true]; rfl
  have hc_zero := (linearIndependent_iff'.mp hli) s₀ c hsum_Kd a₀ ha₀
  exact one_ne_zero (by have := congrArg Subtype.val hc_zero; simp [c, ha₀, hg₁_a₀] at this :
    (1 : E) = 0)

private lemma cyclicShift_iterate_mul_eq_self [NeZero n] {d : ℕ}
    (hn : Module.finrank F E = n) (hd : d ∣ n) (hd0 : 0 < d) (w : ZMod n → (ι → E)) :
    (cyclicShift F E ι n)^[d] (∑ j : Fin (n / d), ((cyclicShift F E ι n)^[d])^[j.val] w) =
      ∑ j : Fin (n / d), ((cyclicShift F E ι n)^[d])^[j.val] w := by
  let m := n / d; have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) hd0
  have hperiod : ((cyclicShift F E ι n)^[d])^[m] w = w := by
    rw [← Function.iterate_mul, Nat.mul_div_cancel' hd, cyclicShift_iterate_eq_id F E ι n hn]
  rw [cyclicShift_iterate_sum]
  have hstep : ∀ j : Fin m, (cyclicShift F E ι n)^[d] (((cyclicShift F E ι n)^[d])^[j.val] w) =
      ((cyclicShift F E ι n)^[d])^[((j.val + 1) % m)] w := fun j ↦ by
    rw [← Function.iterate_succ_apply' ((cyclicShift F E ι n)^[d]) j.val w, Nat.succ_eq_add_one]
    by_cases hlast : j.val + 1 = m
    · rw [hlast, Nat.mod_self, Function.iterate_zero_apply, hperiod]
    · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne j.isLt hlast)]
  simp_rw [hstep]
  let e : Fin m ≃ Fin m :=
    { toFun := fun j ↦ ⟨(j.val + 1) % m, Nat.mod_lt _ hm_pos⟩
      invFun := fun j ↦ ⟨(j.val + (m - 1)) % m, Nat.mod_lt _ hm_pos⟩
      left_inv := fun j ↦ Fin.ext <| by
        dsimp only; rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le hm_pos, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.isLt]
      right_inv := fun j ↦ Fin.ext <| by
        dsimp only; rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel hm_pos, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.isLt] }
  exact Equiv.sum_comp e (fun j : Fin m ↦ ((cyclicShift F E ι n)^[d])^[j.val] w)

/-- **Lunardon's Galois Descent Lemma (spanning form)**: for $d \mid n = [E : F]$ ($d > 0$) and any
$\sigma^d$-invariant $E$-subspace $W$, $\langle W \cap \mathrm{Fix}(\sigma^d) \rangle_E = W$. -/
theorem span_inf_fixedSubspace_eq [Finite F] [NeZero n] {d : ℕ}
    (hn : Module.finrank F E = n) (hd : d ∣ n) (hd0 : 0 < d)
    (W : Submodule E (ZMod n → (ι → E))) (hW : ∀ w ∈ W, (cyclicShift F E ι n)^[d] w ∈ W) :
    Submodule.span E ((W.restrictScalars (IntermediateField.frobeniusPow F E d) ⊓
      fixedSubspace F E ι n d : Submodule (IntermediateField.frobeniusPow F E d) _) :
      Set (ZMod n → (ι → E))) = W := by
  classical
  set Kd := IntermediateField.frobeniusPow F E d; let m := n / d
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) hd0
  apply le_antisymm
  · rw [Submodule.span_le]; intro x hx; exact (SetLike.mem_coe.mp hx).1
  intro w hw
  let tr : E → (ZMod n → (ι → E)) :=
    fun c ↦ ∑ j : Fin m, ((cyclicShift F E ι n)^[d])^[j.val] (c • w)
  have hW_iter : ∀ k : ℕ, ∀ u ∈ W, ((cyclicShift F E ι n)^[d])^[k] u ∈ W := fun k ↦ by
    induction k with
    | zero => exact fun _ hu ↦ hu
    | succ k ih => exact fun u hu ↦ by rw [Function.iterate_succ_apply']; exact hW _ (ih u hu)
  have htr_mem : ∀ c : E, tr c ∈ (W.restrictScalars Kd ⊓ fixedSubspace F E ι n d :
      Submodule Kd _) := fun c ↦
    ⟨Submodule.sum_mem W fun j _ ↦ hW_iter j.val (c • w) (W.smul_mem c hw),
      cyclicShift_iterate_mul_eq_self F E ι n hn hd hd0 (c • w)⟩
  have hfin_Kd : Module.finrank Kd E = m := by
    have hmul := Module.finrank_mul_finrank F Kd E
    rw [IntermediateField.finrank_frobeniusPow_of_dvd (hn.symm ▸ hd), hn] at hmul
    exact Nat.eq_of_mul_eq_mul_left hd0 (hmul.trans (Nat.mul_div_cancel' hd).symm)
  let τ : E ≃ₐ[Kd] E :=
    AlgEquiv.ofCommutes ((qFrob F E) ^ d).toRingEquiv fun c ↦ by
      change ((qFrob F E) ^ d) (c : E) = (c : E)
      rw [qFrob_pow_apply]
      exact (IntermediateField.mem_frobeniusPow (K := F) (L := E)).mp c.property
  have hτ_apply : ∀ (k : ℕ) (x : E), (τ ^ k) x = (qFrob F E)^[d * k] x := fun k x ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, Nat.mul_succ, add_comm, Function.iterate_add_apply]
      change ((qFrob F E) ^ d) ((qFrob F E)^[d * k] x) = _; rw [AlgEquiv.coe_pow]
  have hτ_ord : orderOf τ = m := by
    have hres : AlgEquiv.restrictScalarsHom F τ = (qFrob F E) ^ d := AlgEquiv.ext fun _ ↦ rfl
    rw [← orderOf_injective _ (AlgEquiv.restrictScalarsHom_injective F) τ, hres, orderOf_pow,
      orderOf_qFrob, hn, Nat.gcd_eq_right hd]
  let fpow : Fin m → (E ≃ₐ[Kd] E) := fun j ↦ τ ^ j.val
  have hfpow_inj : Function.Injective fpow := fun j₁ j₂ h ↦
    Fin.ext (pow_injOn_Iio_orderOf (hτ_ord.symm ▸ j₁.isLt) (hτ_ord.symm ▸ j₂.isLt) h)
  have hfpow_bij : Function.Bijective fpow := (Fintype.bijective_iff_injective_and_card fpow).mpr
    ⟨hfpow_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank Kd E, hfin_Kd]⟩
  let b : Module.Basis (Fin m) Kd E :=
    (Module.finBasis Kd E).reindex (Fintype.equivFinOfCardEq (by simp [hfin_Kd]))
  have hinv := Matrix.mooreMatrix_mul_transpose_eq_one_of_isTraceDualPair
    (AlgEquiv.galRingEndHom Kd E) (Equiv.ofBijective fpow hfpow_bij).symm
    (Matrix.isTraceDualPair_galRingEndHom_traceDual Kd E b)
  have hcoeff : ∀ j : Fin m,
      ∑ l : Fin m, b.traceDual l * (τ ^ j.val) (b l) = if j.val = 0 then 1 else 0 := fun j ↦ by
    have hentry := congrFun (congrFun hinv (τ ^ j.val)) (1 : E ≃ₐ[Kd] E)
    rw [Matrix.mul_apply, Matrix.one_apply] at hentry
    have hsum_eq : ∑ l : Fin m, b.traceDual l * (τ ^ j.val) (b l) =
        ∑ l : Fin m, Matrix.mooreMatrix (AlgEquiv.galRingEndHom Kd E) b (τ ^ j.val) l *
          (Matrix.mooreMatrix (AlgEquiv.galRingEndHom Kd E) b.traceDual).transpose l 1 :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [Matrix.transpose_apply, Matrix.mooreMatrix_apply, Matrix.mooreMatrix_apply,
          AlgEquiv.galRingEndHom_apply, AlgEquiv.galRingEndHom_apply, AlgEquiv.one_apply, mul_comm]
    rw [hsum_eq, hentry]
    have hiff : τ ^ j.val = 1 ↔ j.val = 0 := ⟨fun h1 ↦ congrArg Fin.val (hfpow_inj
      (show fpow j = fpow ⟨0, hm_pos⟩ by simpa [fpow] using h1)), fun h0 ↦ by rw [h0, pow_zero]⟩
    by_cases hj : j.val = 0
    · simp [hj]
    · simp [hj, mt hiff.mp hj]
  have hrec : ∑ l : Fin m, b.traceDual l • tr (b l) = w := by
    have hexpand : ∀ l : Fin m, b.traceDual l • tr (b l) = ∑ j : Fin m,
        (b.traceDual l * (τ ^ j.val) (b l)) • ((cyclicShift F E ι n)^[d])^[j.val] w := fun l ↦ by
      simp only [tr, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Function.iterate_mul, cyclicShift_iterate_smul, ← hτ_apply, mul_smul]
    simp_rw [hexpand]; rw [Finset.sum_comm]
    calc ∑ j : Fin m, ∑ l : Fin m,
            (b.traceDual l * (τ ^ j.val) (b l)) • ((cyclicShift F E ι n)^[d])^[j.val] w
      _ = ∑ j : Fin m, (if j.val = 0 then (1 : E) else 0) •
            ((cyclicShift F E ι n)^[d])^[j.val] w :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_smul, hcoeff j]
      _ = w := by
          rw [Finset.sum_eq_single ⟨0, hm_pos⟩]
          · simp
          · intro j _ hjne; simp [show j.val ≠ 0 from fun h ↦ hjne (Fin.ext h)]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [← hrec]; exact Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ (b.traceDual l) (Submodule.subset_span (htr_mem (b l)))

/-- **Lunardon's Galois Descent Lemma (dimension form)**: for $d \mid n = [E : F]$ ($d > 0$) and
any $\sigma^d$-invariant $E$-subspace $W$, $\dim_{K_d}(W \cap \mathrm{Fix}(\sigma^d)) = \dim_E W$.
-/
theorem finrank_inf_fixedSubspace_eq [Finite F] [Finite ι] [NeZero n] {d : ℕ}
    (hn : Module.finrank F E = n) (hd : d ∣ n) (hd0 : 0 < d)
    (W : Submodule E (ZMod n → (ι → E))) (hW : ∀ w ∈ W, (cyclicShift F E ι n)^[d] w ∈ W) :
    Module.finrank (IntermediateField.frobeniusPow F E d)
        ↥(W.restrictScalars (IntermediateField.frobeniusPow F E d) ⊓ fixedSubspace F E ι n d) =
      Module.finrank E W := by
  classical
  let _ := Fintype.ofFinite ι; set Kd := IntermediateField.frobeniusPow F E d
  let M : Submodule Kd (ZMod n → (ι → E)) := W.restrictScalars Kd ⊓ fixedSubspace F E ι n d
  have _ : FiniteDimensional Kd (ZMod n → (ι → E)) := inferInstance
  let bM := Module.finBasis Kd M
  let v : Fin (Module.finrank Kd M) → ZMod n → (ι → E) := fun i ↦ M.subtype (bM i)
  have hli_E : LinearIndependent E v := linearIndependent_over_ext_of_mem_fixedSubspace F E ι n
    (fun i ↦ (bM i).property.2) (bM.linearIndependent.map' M.subtype M.ker_subtype)
  have hspan_E : Submodule.span E (Set.range v) = W := by
    have hM_span : Submodule.span Kd (Set.range v) = M := by
      have hrg : Set.range v = M.subtype '' Set.range bM := Set.range_comp M.subtype bM
      rw [hrg, ← Submodule.map_span, bM.span_eq, Submodule.map_top, Submodule.range_subtype]
    refine le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bM i).property.1)) ?_
    rw [← span_inf_fixedSubspace_eq F E ι n hn hd hd0 W hW, Submodule.span_le]; intro x hx
    have hx' : x ∈ Submodule.span Kd (Set.range v) := by rwa [hM_span]
    exact Submodule.span_induction (fun _ hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem _ (c : E) ha) hx'
  exact (by rw [← hspan_E, finrank_span_eq_card hli_E, Fintype.card_fin] :
    Module.finrank E W = Module.finrank Kd M).symm

private lemma finrank_inf_fixedSubspaceOne_eq_finrank_inf_fixedSubspace [Finite F]
    (W : Submodule E (ZMod n → (ι → E))) :
    Module.finrank F ↥(W.restrictScalars F ⊓ fixedSubspaceOne F E ι n) =
      Module.finrank (IntermediateField.frobeniusPow F E 1)
        ↥(W.restrictScalars (IntermediateField.frobeniusPow F E 1) ⊓ fixedSubspace F E ι n 1) := by
  let e : ↥(W.restrictScalars F ⊓ fixedSubspaceOne F E ι n) ≃ₗ[F]
      ↥(W.restrictScalars (IntermediateField.frobeniusPow F E 1) ⊓ fixedSubspace F E ι n 1) :=
    { toFun := fun x ↦ ⟨x.val, ⟨x.property.1, by
        change (cyclicShift F E ι n)^[1] x.val =
            x.val; rw [Function.iterate_one]; exact x.property.2⟩⟩
      invFun := fun x ↦ ⟨x.val, ⟨x.property.1, by
        have h : (cyclicShift F E ι n)^[1] x.val = x.val :=
            x.property.2; rwa [Function.iterate_one] at h⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq]
  have hK1 : Module.finrank F ↥(IntermediateField.frobeniusPow F E 1) = 1 := by
    rw [IntermediateField.frobeniusPow_one, IntermediateField.finrank_bot]
  have hmul := Module.finrank_mul_finrank F (IntermediateField.frobeniusPow F E 1)
    ↥(W.restrictScalars (IntermediateField.frobeniusPow F E 1) ⊓ fixedSubspace F E ι n 1)
  rw [hK1, one_mul] at hmul; exact hmul.symm

/-- Extending scalars of `cyclicLift U` from $F$ to $E$ preserves dimension. -/
theorem finrank_span_cyclicEmbed_eq [Finite ι] [NeZero n] (hn : Module.finrank F E = n)
    (U : Submodule F (ι → E)) :
    Module.finrank E (Submodule.span E (cyclicLift F E ι n hn U : Set (ZMod n → (ι → E)))) =
      Module.finrank F U := by
  classical
  let _ := Fintype.ofFinite ι; let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let φ : (ι → E) →ₗ[F] (ZMod n → (ι → E)) :=
    (fixedSubspaceOne F E ι n).subtype.comp (cyclicEmbed F E ι n hn).toLinearMap
  have hφ_inj : Function.Injective φ :=
    Subtype.val_injective.comp (cyclicEmbed F E ι n hn).injective
  let bU := Module.finBasis F U
  let v : Fin (Module.finrank F U) → ZMod n → (ι → E) := fun i ↦ φ (U.subtype (bU i))
  have hv_li_F : LinearIndependent F v :=
    (bU.linearIndependent.map' U.subtype U.ker_subtype).map' φ (LinearMap.ker_eq_bot.mpr hφ_inj)
  have hv_li_K1 : LinearIndependent (IntermediateField.frobeniusPow F E 1) v := by
    rw [linearIndependent_iff'] at hv_li_F ⊢; intro s g hsum a ha
    have hbot : ∀ i, (g i : E) ∈ (⊥ : IntermediateField F E) := fun i ↦ by
      rw [← IntermediateField.frobeniusPow_one F E]; exact (g i).property
    choose c hc using fun i ↦ IntermediateField.mem_bot.mp (hbot i)
    have hsum_F : ∑ i ∈ s, c i • v i = 0 := by
      rw [← hsum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; funext k j
      rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, hc i]; rfl
    exact Subtype.ext (by rw [← hc a, hv_li_F s c hsum_F a ha, map_zero]; rfl)
  have hv_li_E : LinearIndependent E v := linearIndependent_over_ext_of_mem_fixedSubspace F E ι n
    (fun i ↦ by
      rw [mem_fixedSubspace_iff, Function.iterate_one]; exact (cyclicEmbed F E ι n hn _).property)
    hv_li_K1
  have hspan : Submodule.span E (cyclicLift F E ι n hn U : Set (ZMod n → (ι → E))) =
      Submodule.span E (Set.range v) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦
      hi ▸ Submodule.subset_span ⟨(bU i : ι → E), (bU i).property, rfl⟩)
    rintro _ ⟨u, hu, rfl⟩
    have hu_rep : u = ∑ i : Fin (Module.finrank F U), bU.repr ⟨u, hu⟩ i • U.subtype (bU i) := by
      have h2 := congrArg U.subtype (bU.sum_repr ⟨u, hu⟩).symm; rwa [map_sum] at h2
    have hmap : φ u = ∑ i : Fin (Module.finrank F U), algebraMap F E (bU.repr ⟨u, hu⟩ i) • v i := by
      conv_lhs => rw [hu_rep]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]; funext k j
      rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
    change φ u ∈ _; rw [hmap]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hspan, finrank_span_eq_card hv_li_E, Fintype.card_fin]

theorem cyclicShift_mem_span_cyclicLift [NeZero n] (hn : Module.finrank F E = n)
    (U : Submodule F (ι → E)) {w : ZMod n → (ι → E)}
    (hw : w ∈ Submodule.span E (cyclicLift F E ι n hn U : Set (ZMod n → (ι → E)))) :
    cyclicShift F E ι n w ∈
      Submodule.span E (cyclicLift F E ι n hn U : Set (ZMod n → (ι → E))) :=
  cyclicShift_mem_span F E ι n (fun x hx ↦ by
    rw [cyclicLift_le_fixedSubspaceOne F E ι n hn U hx]; exact Submodule.subset_span hx) hw

theorem span_cyclicLift_inf_fixedSubspaceOne [Finite ι] [NeZero n] (hn : Module.finrank F E = n)
    (U : Submodule F (ι → E)) :
    (Submodule.span E (cyclicLift F E ι n hn U :
        Set (ZMod n → (ι → E)))).restrictScalars F ⊓ fixedSubspaceOne F E ι n =
      cyclicLift F E ι n hn U := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let W : Submodule E (ZMod n → (ι → E)) :=
    Submodule.span E (cyclicLift F E ι n hn U : Set (ZMod n → (ι → E)))
  have hle : cyclicLift F E ι n hn U ≤ W.restrictScalars F ⊓ fixedSubspaceOne F E ι n :=
    le_inf (fun _ hx ↦ Submodule.subset_span hx) (cyclicLift_le_fixedSubspaceOne F E ι n hn U)
  have hdim : Module.finrank F (cyclicLift F E ι n hn U) =
      Module.finrank F ↥(W.restrictScalars F ⊓ fixedSubspaceOne F E ι n) := by
    rw [finrank_inf_fixedSubspaceOne_eq_finrank_inf_fixedSubspace F E ι n W,
      finrank_inf_fixedSubspace_eq F E ι n hn (one_dvd n) Nat.one_pos W (fun w hw ↦ by
        simpa [Function.iterate_one] using cyclicShift_mem_span_cyclicLift F E ι n hn U hw),
      finrank_span_cyclicEmbed_eq F E ι n hn U, finrank_cyclicLift]
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

end FixedSubspaceAndDescent

/-! ### 3. Desarguesian Spreads and Intersection Dimension Identities -/

section DesarguesianSpread
variable (F E ι : Type*) [Field F] [Field E] [Algebra F E] [Finite E] (n : ℕ)

/-- The $E$-subspace spanned by the $\sigma$-orbit of `coordEmbed 0 v`. -/
noncomputable def spreadSpace (v : ι → E) : Submodule E (ZMod n → (ι → E)) :=
  Submodule.span E
    (Set.range fun k : Fin n ↦ (cyclicShift F E ι n)^[k.val] (coordEmbed E ι n 0 v))

theorem spreadSpace_def (v : ι → E) :
    spreadSpace F E ι n v = Submodule.span E
      (Set.range fun k : Fin n ↦ (cyclicShift F E ι n)^[k.val] (coordEmbed E ι n 0 v)) := rfl

theorem mem_spreadSpace_iff [NeZero n] (v : ι → E) (w : ZMod n → (ι → E)) :
    w ∈ spreadSpace F E ι n v ↔
      ∀ i : ZMod n, ∃ c : E, w i = c • (fun j ↦ (qFrob F E)^[i.val] (v j)) := by
  constructor
  · intro hw
    refine Submodule.span_induction ?_ (fun _ ↦ ⟨0, by simp⟩)
      (fun _ _ _ _ hx hy i ↦ by
        obtain ⟨c₁, hc₁⟩ := hx i; obtain ⟨c₂, hc₂⟩ := hy i
        exact ⟨c₁ + c₂, by simp [hc₁, hc₂, add_smul]⟩)
      (fun a _ _ hx i ↦ by obtain ⟨c, hc⟩ := hx i; exact ⟨a * c, by simp [hc, mul_smul]⟩) hw
    rintro _ ⟨k, rfl⟩ i; dsimp only; rw [cyclicShift_iterate_coordEmbed, zero_add, coordEmbed_apply]
    by_cases hik : i = (k.val : ZMod n)
    · subst hik; exact ⟨1, by rw [Pi.single_eq_same, one_smul, ZMod.val_natCast_of_lt k.isLt]⟩
    · exact ⟨0, by simp [Pi.single_eq_of_ne hik]⟩
  · intro hw; choose c hc using hw
    have hsum : w = ∑ k : Fin n,
        c (k.val : ZMod n) • (cyclicShift F E ι n)^[k.val] (coordEmbed E ι n 0 v) := by
      funext i j; rw [Finset.sum_apply, Finset.sum_apply,
        Finset.sum_eq_single (⟨i.val, i.val_lt⟩ : Fin n)]
      · rw [cyclicShift_iterate_coordEmbed, zero_add, Pi.smul_apply, Pi.smul_apply,
          coordEmbed_apply, ZMod.natCast_zmod_val, Pi.single_eq_same, hc i]; rfl
      · intro k _ hkne
        have hik : i ≠ (k.val : ZMod n) := fun h ↦ hkne <| Fin.ext <| by
          simpa [ZMod.val_natCast_of_lt k.isLt] using congrArg ZMod.val h.symm
        rw [cyclicShift_iterate_coordEmbed, zero_add, Pi.smul_apply, Pi.smul_apply,
          coordEmbed_apply, Pi.single_eq_of_ne hik, Pi.zero_apply, smul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsum]; exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem cyclicShift_mem_spreadSpace [NeZero n] (hn : Module.finrank F E = n) (v : ι → E)
    {w : ZMod n → (ι → E)} (hw : w ∈ spreadSpace F E ι n v) :
    cyclicShift F E ι n w ∈ spreadSpace F E ι n v :=
  cyclicShift_mem_span F E ι n (by
    rintro _ ⟨k, rfl⟩; dsimp only
    rw [← Function.iterate_succ_apply' (cyclicShift F E ι n) k.val (coordEmbed E ι n 0 v),
      Nat.succ_eq_add_one]
    by_cases hk : k.val + 1 = n
    · rw [hk, cyclicShift_iterate_eq_id F E ι n hn]
      exact Submodule.subset_span ⟨⟨0, NeZero.pos n⟩, by simp⟩
    · exact Submodule.subset_span ⟨⟨k.val + 1, lt_of_le_of_ne k.isLt hk⟩, rfl⟩) hw

/-- The Desarguesian spread element corresponding to $(E \cdot v)|_F$ under `cyclicEmbed`. -/
noncomputable def spreadElement [NeZero n] (hn : Module.finrank F E = n) (v : ι → E) :
    Submodule F (fixedSubspaceOne F E ι n) :=
  ((E ∙ v).restrictScalars F).map (cyclicEmbed F E ι n hn).toLinearMap

theorem spreadElement_def [NeZero n] (hn : Module.finrank F E = n) (v : ι → E) :
    spreadElement F E ι n hn v =
      ((E ∙ v).restrictScalars F).map (cyclicEmbed F E ι n hn).toLinearMap := rfl

@[simp, grind =] theorem mem_spreadElement_iff [NeZero n] (hn : Module.finrank F E = n) (v : ι → E)
    (w : fixedSubspaceOne F E ι n) :
    w ∈ spreadElement F E ι n hn v ↔ ∃ c : E, cyclicEmbed F E ι n hn (c • v) = w := by
  simp only [spreadElement, Submodule.mem_map, Submodule.restrictScalars_mem,
    Submodule.mem_span_singleton, LinearEquiv.coe_toLinearMap]
  exact ⟨fun ⟨_, ⟨c, rfl⟩, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨c • v, ⟨c, rfl⟩, hc⟩⟩

theorem map_subtype_spreadElement [NeZero n] (hn : Module.finrank F E = n) (v : ι → E) :
    (spreadElement F E ι n hn v).map (fixedSubspaceOne F E ι n).subtype =
      (spreadSpace F E ι n v).restrictScalars F ⊓ fixedSubspaceOne F E ι n := by
  ext w; simp only [Submodule.mem_map, Submodule.coe_subtype, Submodule.mem_inf,
    Submodule.restrictScalars_mem, mem_spreadSpace_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩; obtain ⟨c, rfl⟩ := (mem_spreadElement_iff F E ι n hn v u).mp hu
    refine ⟨fun i ↦ ⟨(qFrob F E)^[i.val] c, ?_⟩, (cyclicEmbed F E ι n hn (c • v)).property⟩
    funext j; simp only [cyclicEmbed_apply, Pi.smul_apply, smul_eq_mul, ← AlgEquiv.coe_pow, map_mul]
  · rintro ⟨hsp, hfix⟩; obtain ⟨c, hc⟩ := hsp 0
    have hw0 : w 0 = c • v := by simpa [ZMod.val_zero] using hc
    refine ⟨⟨w, hfix⟩, (mem_spreadElement_iff F E ι n hn v ⟨w, hfix⟩).mpr
      ⟨c, (cyclicEmbed F E ι n hn).symm.injective ?_⟩, rfl⟩
    rw [LinearEquiv.symm_apply_apply, cyclicEmbed_symm_apply]; exact hw0.symm

theorem spreadSpace_eq_span_cyclicLift [NeZero n] (hn : Module.finrank F E = n) (v : ι → E) :
    spreadSpace F E ι n v = Submodule.span E
      (cyclicLift F E ι n hn ((E ∙ v).restrictScalars F) : Set (ZMod n → (ι → E))) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hlift : (cyclicLift F E ι n hn ((E ∙ v).restrictScalars F) : Set (ZMod n → (ι → E))) =
      (((spreadSpace F E ι n v).restrictScalars (IntermediateField.frobeniusPow F E 1) ⊓
        fixedSubspace F E ι n 1 :
        Submodule (IntermediateField.frobeniusPow F E 1) _) : Set (ZMod n → (ι → E))) := by
    have h1 : cyclicLift F E ι n hn ((E ∙ v).restrictScalars F) =
        (spreadElement F E ι n hn v).map (fixedSubspaceOne F E ι n).subtype := by
      simp [cyclicLift, spreadElement, Submodule.map_comp]
    rw [h1, map_subtype_spreadElement F E ι n hn v]; ext x; simp
  rw [hlift]
  exact (span_inf_fixedSubspace_eq F E ι n hn (one_dvd n) Nat.one_pos (spreadSpace F E ι n v)
    (fun w hw ↦ by simpa [Function.iterate_one] using
      cyclicShift_mem_spreadSpace F E ι n hn v hw)).symm

/-- The Desarguesian spread on `fixedSubspaceOne`. -/
noncomputable def desarguesianSpread [NeZero n] (hn : Module.finrank F E = n) :
    Set (Submodule F (fixedSubspaceOne F E ι n)) :=
  {S | ∃ v : ι → E, v ≠ 0 ∧ S = spreadElement F E ι n hn v}

@[simp, grind =] theorem mem_desarguesianSpread_iff [NeZero n] (hn : Module.finrank F E = n)
    (S : Submodule F (fixedSubspaceOne F E ι n)) :
    S ∈ desarguesianSpread F E ι n hn ↔
      ∃ v : ι → E, v ≠ 0 ∧ S = spreadElement F E ι n hn v := Iff.rfl

/-- **Desarguesian spread theorem**: `desarguesianSpread` is an `IsSpread n` on
`fixedSubspaceOne`. -/
theorem isSpread_desarguesianSpread [NeZero n] (hn : Module.finrank F E = n) :
    IsSpread n (desarguesianSpread F E ι n hn) := by
  let S₀ : Set (Submodule F (ι → E)) := {U | ∃ v : ι → E, v ≠ 0 ∧ U = (E ∙ v).restrictScalars F}
  have hS₀ : IsSpread n S₀ := by
    refine ⟨⟨?_, ?_⟩, fun v hv0 ↦ ⟨(E ∙ v).restrictScalars F, ⟨v, hv0, rfl⟩,
      Submodule.subset_span (Set.mem_singleton v)⟩⟩
    · rintro U ⟨v, hv0, rfl⟩
      have hmul := Module.finrank_mul_finrank F E (E ∙ v)
      rw [finrank_span_singleton hv0, mul_one, hn] at hmul; exact hmul.symm
    · rintro U₁ ⟨v₁, hv₁, rfl⟩ U₂ ⟨v₂, hv₂, rfl⟩ hne
      rw [Submodule.disjoint_def]; intro x hx1 hx2; by_contra hx0
      have hL1 : (E ∙ x) = (E ∙ v₁) := Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem x _).mpr hx1)
        (by rw [finrank_span_singleton hx0, finrank_span_singleton hv₁])
      have hL2 : (E ∙ x) = (E ∙ v₂) := Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem x _).mpr hx2)
        (by rw [finrank_span_singleton hx0, finrank_span_singleton hv₂])
      exact hne (congrArg (Submodule.restrictScalars F) (hL1.symm.trans hL2))
  have hmap : (Submodule.map (cyclicEmbed F E ι n hn).toLinearMap) '' S₀ =
      desarguesianSpread F E ι n hn := by
    ext S; simp only [Set.mem_image, mem_desarguesianSpread_iff, S₀, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨v, hv0, rfl⟩, hS⟩ ↦ ⟨v, hv0, hS.symm⟩,
      fun ⟨v, hv0, hS⟩ ↦ ⟨(E ∙ v).restrictScalars F, ⟨v, hv0, rfl⟩, hS.symm⟩⟩
  rw [← hmap]; exact hS₀.map (cyclicEmbed F E ι n hn)

/-- **Intersection dimension identity (first identity)**:
$\dim_E(\mathrm{spreadSpace}\, v \cap \langle \mathrm{cyclicLift}\, U \rangle_E) =
\dim_F((E \cdot v) \cap U)$. -/
theorem finrank_spreadSpace_inf_span_cyclicEmbed [Finite ι] [NeZero n]
    (hn : Module.finrank F E = n) (U : Submodule F (ι → E)) (v : ι → E) :
    Module.finrank E ↥(spreadSpace F E ι n v ⊓
        Submodule.span E (cyclicLift F E ι n hn U : Set (ZMod n → (ι → E)))) =
      Module.finrank F ↥((E ∙ v).restrictScalars F ⊓ U) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let W : Submodule E (ZMod n → (ι → E)) := spreadSpace F E ι n v ⊓
    Submodule.span E (cyclicLift F E ι n hn U : Set (ZMod n → (ι → E)))
  have hW_fix : ∀ w ∈ W, (cyclicShift F E ι n)^[1] w ∈ W := fun w hw ↦ by
    rw [Function.iterate_one]
    exact ⟨cyclicShift_mem_spreadSpace F E ι n hn v hw.1,
      cyclicShift_mem_span_cyclicLift F E ι n hn U hw.2⟩
  have hinf_eq : W.restrictScalars F ⊓ fixedSubspaceOne F E ι n =
      cyclicLift F E ι n hn ((E ∙ v).restrictScalars F ⊓ U) := by
    have h1 : W.restrictScalars F ⊓ fixedSubspaceOne F E ι n =
        ((spreadSpace F E ι n v).restrictScalars F ⊓ fixedSubspaceOne F E ι n) ⊓
          ((Submodule.span E (cyclicLift F E ι n hn U :
            Set (ZMod n → (ι → E)))).restrictScalars F ⊓ fixedSubspaceOne F E ι n) := by
      ext x; simp [W, and_assoc, and_left_comm, and_comm]
    rw [h1, ← map_subtype_spreadElement F E ι n hn v,
      span_cyclicLift_inf_fixedSubspaceOne F E ι n hn U,
      show (spreadElement F E ι n hn v).map (fixedSubspaceOne F E ι n).subtype =
        cyclicLift F E ι n hn ((E ∙ v).restrictScalars F) by
        simp [cyclicLift, spreadElement, Submodule.map_comp]]
    exact (Submodule.map_inf _
      (Subtype.val_injective.comp (cyclicEmbed F E ι n hn).injective)).symm
  rw [← finrank_inf_fixedSubspace_eq F E ι n hn (one_dvd n) Nat.one_pos W hW_fix,
    ← finrank_inf_fixedSubspaceOne_eq_finrank_inf_fixedSubspace F E ι n W, hinf_eq,
    finrank_cyclicLift]

/-- **Intersection dimension identity (projection from $\bigoplus_{i \ne 0} V_i$)**: if
$0 < \dim_F((E \cdot v) \cap U)$, intersecting further with $\bigoplus_{i \ne 0} V_i$ drops
dimension by $1$. -/
theorem finrank_spreadSpace_inf_span_cyclicEmbed_inf_complZero [Finite ι] [NeZero n]
    (hn : Module.finrank F E = n) (U : Submodule F (ι → E)) (v : ι → E)
    (hpos : 0 < Module.finrank F ↥((E ∙ v).restrictScalars F ⊓ U)) :
    Module.finrank E ↥(spreadSpace F E ι n v ⊓
        Submodule.span E (cyclicLift F E ι n hn U : Set (ZMod n → (ι → E))) ⊓
        (⨆ (i : ZMod n) (_ : i ≠ 0), coordSubspace E ι n i)) + 1 =
      Module.finrank F ↥((E ∙ v).restrictScalars F ⊓ U) := by
  let _ := Fintype.ofFinite ι
  let W : Submodule E (ZMod n → (ι → E)) := spreadSpace F E ι n v ⊓
    Submodule.span E (cyclicLift F E ι n hn U : Set (ZMod n → (ι → E)))
  let H : Submodule E (ZMod n → (ι → E)) := ⨆ (i : ZMod n) (_ : i ≠ 0), coordSubspace E ι n i
  let f : W →ₗ[E] (ι → E) := (coordProj E ι n 0).comp W.subtype
  have hker_dim : Module.finrank E (LinearMap.ker f) = Module.finrank E ↥(W ⊓ H) := by
    have hker : LinearMap.ker f = (W ⊓ H).comap W.subtype := by
      ext ⟨w, hw⟩; simp [f, H, mem_iSup_coordSubspace_ne_zero_iff]
    rw [hker]
    have h1 := (Submodule.equivMapOfInjective W.subtype W.injective_subtype
      ((W ⊓ H).comap W.subtype)).finrank_eq
    rwa [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_left] at h1
  have hrange_le : LinearMap.range f ≤ (E ∙ v) := by
    rintro _ ⟨⟨w, hw⟩, rfl⟩; obtain ⟨c, hc⟩ := (mem_spreadSpace_iff F E ι n v w).mp hw.1 0
    have hw0 : w 0 = c • v := by simpa [ZMod.val_zero] using hc
    change w 0 ∈ E ∙ v; rw [hw0]; exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (E ∙ v).restrictScalars F ⊓ U)
    (fun hbot ↦ by rw [hbot, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos)
  have hv0 : v ≠ 0 := by rintro rfl; exact hu0 (by simpa using hu.1)
  have hu_range : u ∈ LinearMap.range f := by
    have hu_lift : (cyclicEmbed F E ι n hn u : ZMod n → (ι → E)) ∈ W := by
      refine ⟨?_, Submodule.subset_span ⟨u, hu.2, rfl⟩⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu.1
      rw [SetLike.mem_coe, mem_spreadSpace_iff]; intro i; refine ⟨(qFrob F E)^[i.val] c, ?_⟩
      funext j; rw [cyclicEmbed_apply, ← hc]
      simp only [Pi.smul_apply, smul_eq_mul, ← AlgEquiv.coe_pow, map_mul]
    refine ⟨⟨(cyclicEmbed F E ι n hn u : ZMod n → (ι → E)), hu_lift⟩, ?_⟩
    funext j; change (cyclicEmbed F E ι n hn u : ZMod n → (ι → E)) 0 j = u j
    rw [cyclicEmbed_apply, ZMod.val_zero, Function.iterate_zero_apply]
  have hrange_eq : LinearMap.range f = (E ∙ v) := by
    refine le_antisymm hrange_le ?_
    have hEu : (E ∙ u) ≤ LinearMap.range f := (Submodule.span_singleton_le_iff_mem u _).mpr hu_range
    have hEu_eq : (E ∙ u) = (E ∙ v) := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem u _).mpr hu.1)
      (by rw [finrank_span_singleton hu0, finrank_span_singleton hv0])
    rwa [hEu_eq] at hEu
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange_eq, finrank_span_singleton hv0, hker_dim, add_comm] at hrk
  rw [hrk, finrank_spreadSpace_inf_span_cyclicEmbed F E ι n hn U v]

end DesarguesianSpread

/-! ### 4. Cyclic $\sigma$-Orbit Linear Dependence Lemma -/

section CyclicOrbitDependence
variable (F E ι : Type*) [Field F] [Field E] [Algebra F E] [Finite E] (n : ℕ)

/-- The $E$-subspace spanned by the $\sigma$-orbit of a vector $v$. -/
noncomputable def cyclicOrbitSpan (v : ZMod n → (ι → E)) : Submodule E (ZMod n → (ι → E)) :=
  Submodule.span E (Set.range fun i : Fin n ↦ (cyclicShift F E ι n)^[i.val] v)

theorem cyclicOrbitSpan_def (v : ZMod n → (ι → E)) :
    cyclicOrbitSpan F E ι n v =
      Submodule.span E (Set.range fun i : Fin n ↦ (cyclicShift F E ι n)^[i.val] v) := rfl

theorem cyclicShift_mem_cyclicOrbitSpan [NeZero n] (hn : Module.finrank F E = n)
    (v : ZMod n → (ι → E)) {w : ZMod n → (ι → E)} (hw : w ∈ cyclicOrbitSpan F E ι n v) :
    cyclicShift F E ι n w ∈ cyclicOrbitSpan F E ι n v :=
  cyclicShift_mem_span F E ι n (by
    rintro _ ⟨i, rfl⟩; dsimp only
    rw [← Function.iterate_succ_apply' (cyclicShift F E ι n) i.val v, Nat.succ_eq_add_one]
    by_cases hi : i.val + 1 = n
    · rw [hi, cyclicShift_iterate_eq_id F E ι n hn]
      exact Submodule.subset_span ⟨⟨0, NeZero.pos n⟩, by simp⟩
    · exact Submodule.subset_span ⟨⟨i.val + 1, lt_of_le_of_ne i.isLt hi⟩, rfl⟩) hw

theorem cyclicShift_iterate_mem_cyclicOrbitSpan [NeZero n] (hn : Module.finrank F E = n)
    (v : ZMod n → (ι → E)) (t : ℕ) : (cyclicShift F E ι n)^[t] v ∈ cyclicOrbitSpan F E ι n v := by
  induction t with
  | zero => exact Submodule.subset_span ⟨⟨0, NeZero.pos n⟩, by simp⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']; exact cyclicShift_mem_cyclicOrbitSpan F E ι n hn v ih

/-- The first `k = finrank E (cyclicOrbitSpan v)` orbit vectors are $E$-linearly independent. -/
theorem linearIndependent_cyclicShift_orbit [Finite ι] [NeZero n] (v : ZMod n → (ι → E)) :
    LinearIndependent E
      (fun i : Fin (Module.finrank E (cyclicOrbitSpan F E ι n v)) ↦
        (cyclicShift F E ι n)^[i.val] v) := by
  let _ := Fintype.ofFinite ι; set k := Module.finrank E (cyclicOrbitSpan F E ι n v)
  suffices h : ∀ m : ℕ, m ≤ k →
      LinearIndependent E (fun i : Fin m ↦ (cyclicShift F E ι n)^[i.val] v) from h k le_rfl
  intro m hm; induction m with
  | zero => exact linearIndependent_empty_type
  | succ m ih =>
    have hli_m := ih (Nat.le_of_succ_le hm)
    by_cases hmem : (cyclicShift F E ι n)^[m] v ∈
        Submodule.span E (Set.range fun i : Fin m ↦ (cyclicShift F E ι n)^[i.val] v)
    · let S : Submodule E (ZMod n → (ι → E)) :=
        Submodule.span E (Set.range fun i : Fin m ↦ (cyclicShift F E ι n)^[i.val] v)
      have hS_closed : ∀ w ∈ S, cyclicShift F E ι n w ∈ S := fun w hw ↦
        cyclicShift_mem_span F E ι n (by
          rintro _ ⟨i, rfl⟩; dsimp only
          rw [← Function.iterate_succ_apply' (cyclicShift F E ι n) i.val v, Nat.succ_eq_add_one]
          by_cases hi : i.val + 1 = m
          · rwa [hi]
          · exact Submodule.subset_span ⟨⟨i.val + 1, lt_of_le_of_ne i.isLt hi⟩, rfl⟩) hw
      have horb_le : cyclicOrbitSpan F E ι n v ≤ S := by
        rw [cyclicOrbitSpan_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
        have hall : ∀ t : ℕ, (cyclicShift F E ι n)^[t] v ∈ S := fun t ↦ by
          induction t with
          | zero =>
            by_cases hm0 : m = 0
            · subst hm0; have hbot : S = ⊥ := by simp [S]
              have hv0 : v = 0 := by simpa [hbot] using hmem
              rw [Function.iterate_zero_apply, hv0]; exact Submodule.zero_mem S
            · exact Submodule.subset_span ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, by simp⟩
          | succ t iht => rw [Function.iterate_succ_apply']; exact hS_closed _ iht
        exact hall j.val
      have hdim_le : k ≤ m := by
        calc k = Module.finrank E (cyclicOrbitSpan F E ι n v) := rfl
          _ ≤ Module.finrank E S := Submodule.finrank_mono horb_le
          _ = m := by rw [finrank_span_eq_card hli_m, Fintype.card_fin]
      omega
    · rw [Fintype.linearIndependent_iff]; intro g hg
      have hlast : g (Fin.last m) = 0 := by
        by_contra hne; rw [Fin.sum_univ_castSucc] at hg
        simp only [Fin.val_castSucc, Fin.val_last] at hg; refine hmem ?_
        have heq : (cyclicShift F E ι n)^[m] v = ∑ i : Fin m,
            (-(g (Fin.last m))⁻¹ * g i.castSucc) • (cyclicShift F E ι n)^[i.val] v := by
          calc (cyclicShift F E ι n)^[m] v
            _ = (g (Fin.last m))⁻¹ • -(∑ i : Fin m,
                  g i.castSucc • (cyclicShift F E ι n)^[i.val] v) := by
                rw [← eq_neg_of_add_eq_zero_right hg, inv_smul_smul₀ hne]
            _ = _ := by
                rw [smul_neg, ← neg_smul, Finset.smul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
        rw [heq]; exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero] at hg
      have hprev := Fintype.linearIndependent_iff.mp hli_m (fun i : Fin m ↦ g i.castSucc) hg
      intro i; refine Fin.lastCases hlast (fun j ↦ hprev j) i

/-- The first `k = finrank E (cyclicOrbitSpan v)` orbit vectors span `cyclicOrbitSpan v`. -/
theorem span_cyclicShift_orbit_eq [Finite ι] [NeZero n] (hn : Module.finrank F E = n)
    (v : ZMod n → (ι → E)) :
    Submodule.span E (Set.range fun i : Fin (Module.finrank E (cyclicOrbitSpan F E ι n v)) ↦
        (cyclicShift F E ι n)^[i.val] v) = cyclicOrbitSpan F E ι n v := by
  let _ := Fintype.ofFinite ι
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_)
    (by rw [finrank_span_eq_card (linearIndependent_cyclicShift_orbit F E ι n v), Fintype.card_fin])
  rintro _ ⟨i, rfl⟩; exact cyclicShift_iterate_mem_cyclicOrbitSpan F E ι n hn v i.val

private lemma coordProj_cyclicShift_iterate_apply (t : ℕ) (v : ZMod n → (ι → E)) (idx : ZMod n) :
    coordEmbed E ι n idx ((cyclicShift F E ι n)^[t] v idx) =
      (cyclicShift F E ι n)^[t] (coordEmbed E ι n (idx - t) (v (idx - t))) := by
  funext a j
  rw [cyclicShift_iterate_coordEmbed, sub_add_cancel, coordEmbed_apply, coordEmbed_apply]
  by_cases ha : a = idx
  · subst ha; rw [Pi.single_eq_same, Pi.single_eq_same, cyclicShift_iterate_apply]
  · simp [Pi.single_eq_of_ne ha]

/-- **Cyclic $\sigma$-orbit linear dependence lemma (first part)**: if $0 < k < n$, for every
$i < n - k$ there is a nonzero $c : \mathrm{Fin}\, k \to E$ expressing block $k + i$ in terms of
shifted blocks $0, \dots, k - 1$. -/
theorem cyclicOrbit_component_mem_span [Finite ι] [NeZero n] (hn : Module.finrank F E = n)
    (v : ZMod n → (ι → E))
    (hk0 : 0 < Module.finrank E (cyclicOrbitSpan F E ι n v))
    (hkn : Module.finrank E (cyclicOrbitSpan F E ι n v) < n)
    {i : ℕ} (hi : i < n - Module.finrank E (cyclicOrbitSpan F E ι n v)) :
    ∃ c : Fin (Module.finrank E (cyclicOrbitSpan F E ι n v)) → E, c ≠ 0 ∧
      coordEmbed E ι n (Module.finrank E (cyclicOrbitSpan F E ι n v) + i : ZMod n)
          (v (Module.finrank E (cyclicOrbitSpan F E ι n v) + i : ZMod n)) =
        ∑ l : Fin (Module.finrank E (cyclicOrbitSpan F E ι n v)), c l •
          (cyclicShift F E ι n)^[Module.finrank E (cyclicOrbitSpan F E ι n v) + i - l.val]
            (coordEmbed E ι n (l.val : ZMod n) (v (l.val : ZMod n))) := by
  classical
  set k := Module.finrank E (cyclicOrbitSpan F E ι n v) with hk_def
  have hm_mem : (cyclicShift F E ι n)^[n - 1 - i] v ∈
      Submodule.span E (Set.range fun j : Fin k ↦ (cyclicShift F E ι n)^[j.val] v) := by
    rw [span_cyclicShift_orbit_eq F E ι n hn v]
    exact cyclicShift_iterate_mem_cyclicOrbitSpan F E ι n hn v (n - 1 - i)
  rcases (Fintype.range_linearCombination E
    (fun j : Fin k ↦ (cyclicShift F E ι n)^[j.val] v)).symm ▸ hm_mem with ⟨a, ha⟩
  have ha_sum : (cyclicShift F E ι n)^[n - 1 - i] v =
      ∑ j : Fin k, a j • (cyclicShift F E ι n)^[j.val] v := by
    simpa [Fintype.linearCombination_apply] using ha.symm
  have hv0 : v ≠ 0 := by
    rintro rfl
    have hbot : cyclicOrbitSpan F E ι n 0 = ⊥ := by
      rw [cyclicOrbitSpan_def, Submodule.span_eq_bot]
      rintro _ ⟨j, rfl⟩; exact cyclicShift_iterate_zero F E ι n j.val
    rw [hk_def, hbot, finrank_bot] at hk0; exact Nat.lt_irrefl 0 hk0
  have ha0 : a ≠ 0 := fun h0 ↦ by
    rw [h0] at ha_sum; simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at ha_sum
    exact hv0 (((cyclicShift F E ι n).injective.iterate (n - 1 - i))
      (ha_sum.trans (cyclicShift_iterate_zero F E ι n (n - 1 - i)).symm))
  let idx : ZMod n := ((k - 1 : ℕ) : ZMod n)
  let P : (ZMod n → (ι → E)) →ₗ[E] (ZMod n → (ι → E)) :=
    (coordEmbed E ι n idx).comp (coordProj E ι n idx)
  have hproj := congrArg P ha_sum; rw [map_sum] at hproj
  have hshift := congrArg ((cyclicShift F E ι n)^[i + 1]) hproj
  rw [cyclicShift_iterate_sum] at hshift
  have hlhs : (cyclicShift F E ι n)^[i + 1] (P ((cyclicShift F E ι n)^[n - 1 - i] v)) =
      coordEmbed E ι n ((k : ZMod n) + (i : ZMod n)) (v ((k : ZMod n) + (i : ZMod n))) := by
    change (cyclicShift F E ι n)^[i + 1]
      (coordEmbed E ι n idx ((cyclicShift F E ι n)^[n - 1 - i] v idx)) = _
    rw [coordProj_cyclicShift_iterate_apply, ← Function.iterate_add_apply,
      show (i + 1) + (n - 1 - i) = n by omega, cyclicShift_iterate_eq_id F E ι n hn]
    have h2z : ((n - 1 - i : ℕ) : ZMod n) + ((i + 1 : ℕ) : ZMod n) = 0 := by
      rw [← Nat.cast_add, show (n - 1 - i) + (i + 1) = n by omega, ZMod.natCast_self]
    have hidx : idx - ((n - 1 - i : ℕ) : ZMod n) = (k : ZMod n) + (i : ZMod n) := by
      rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right h2z, ← Nat.cast_add,
        show (k - 1) + (i + 1) = k + i by omega, Nat.cast_add]
    rw [hidx]
  let rev : Fin k ≃ Fin k := Fin.revPerm
  let c : Fin k → E := fun l ↦ (qFrob F E)^[i + 1] (a (rev l))
  have hc0 : c ≠ 0 := fun h0 ↦ ha0 <| funext fun j ↦
    (qFrob_iterate_eq_zero_iff F E (i + 1)).mp <| by
      simpa [c, Equiv.apply_symm_apply] using congrFun h0 (rev.symm j)
  refine ⟨c, hc0, ?_⟩; rw [← hlhs, hshift]
  have hrhs_term : ∀ j : Fin k,
      (cyclicShift F E ι n)^[i + 1] (P (a j • (cyclicShift F E ι n)^[j.val] v)) =
        (qFrob F E)^[i + 1] (a j) • (cyclicShift F E ι n)^[k + i - (rev j).val]
          (coordEmbed E ι n (((rev j).val : ℕ) : ZMod n) (v (((rev j).val : ℕ) : ZMod n))) := by
    intro j; rw [map_smul, cyclicShift_iterate_smul]
    change (qFrob F E)^[i + 1] (a j) • (cyclicShift F E ι n)^[i + 1]
      (coordEmbed E ι n idx ((cyclicShift F E ι n)^[j.val] v idx)) = _
    rw [coordProj_cyclicShift_iterate_apply, ← Function.iterate_add_apply]
    have hrev_val : (rev j).val = k - 1 - j.val := by
      change j.rev.val = k - 1 - j.val; rw [Fin.val_rev]; omega
    have hidx : idx - (j.val : ZMod n) = ((rev j).val : ZMod n) := by
      apply eq_of_sub_eq_zero; rw [sub_sub, ← Nat.cast_add, add_comm j.val (rev j).val, hrev_val,
        show k - 1 - j.val + j.val = k - 1 by omega, sub_self]
    rw [show i + 1 + j.val = k + i - (rev j).val by omega, hidx]
  simp_rw [hrhs_term]
  rw [← Equiv.sum_comp rev (fun l : Fin k ↦ c l • (cyclicShift F E ι n)^[k + i - l.val]
    (coordEmbed E ι n (l.val : ZMod n) (v (l.val : ZMod n))))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrr : rev (rev j) = j := Fin.rev_rev j; dsimp only [c]; rw [hrr]

/-- **Cyclic $\sigma$-orbit linear dependence lemma (second part)**: if $0 < k < n$ and some
coordinate $v_j = 0$, some index $h : \mathrm{Fin}\, k$ can be omitted from all spans for
$i < n - k$ and lies in the span of the remaining $k - 1$ shifted coordinates. -/
theorem cyclicOrbit_component_mem_span_of_exists_zero [Finite ι] [NeZero n]
    (hn : Module.finrank F E = n) (v : ZMod n → (ι → E))
    (hk0 : 0 < Module.finrank E (cyclicOrbitSpan F E ι n v))
    (hkn : Module.finrank E (cyclicOrbitSpan F E ι n v) < n)
    (hzero : ∃ j : ZMod n, v j = 0) :
    ∃ h : Fin (Module.finrank E (cyclicOrbitSpan F E ι n v)),
      (∀ i < n - Module.finrank E (cyclicOrbitSpan F E ι n v),
        coordEmbed E ι n (Module.finrank E (cyclicOrbitSpan F E ι n v) + i : ZMod n)
            (v (Module.finrank E (cyclicOrbitSpan F E ι n v) + i : ZMod n)) ∈
          Submodule.span E
            {w | ∃ l : Fin (Module.finrank E (cyclicOrbitSpan F E ι n v)), l ≠ h ∧
              w = (cyclicShift F E ι n)^[Module.finrank E (cyclicOrbitSpan F E ι n v) + i - l.val]
                (coordEmbed E ι n (l.val : ZMod n) (v (l.val : ZMod n)))}) ∧
      (cyclicShift F E ι n)^[Module.finrank E (cyclicOrbitSpan F E ι n v) - 1 - h.val]
          (coordEmbed E ι n (h.val : ZMod n) (v (h.val : ZMod n))) ∈
        Submodule.span E
          {w | ∃ l : Fin (Module.finrank E (cyclicOrbitSpan F E ι n v)), l ≠ h ∧
            w = (cyclicShift F E ι n)^[Module.finrank E (cyclicOrbitSpan F E ι n v) - 1 - l.val]
              (coordEmbed E ι n (l.val : ZMod n) (v (l.val : ZMod n)))} := by
  classical
  set k := Module.finrank E (cyclicOrbitSpan F E ι n v)
  obtain ⟨j, hvj⟩ := hzero; have hj_lt : j.val < n := j.val_lt
  by_cases hjk : j.val < k
  · let h : Fin k := ⟨j.val, hjk⟩
    have hvh : v (h.val : ZMod n) = 0 := by simpa [h, ZMod.natCast_zmod_val] using hvj
    refine ⟨h, fun i hi ↦ ?_, by
      rw [hvh, map_zero, cyclicShift_iterate_zero]; exact Submodule.zero_mem _⟩
    obtain ⟨c, _, hc⟩ := cyclicOrbit_component_mem_span F E ι n hn v hk0 hkn hi
    rw [hc]; refine Submodule.sum_mem _ fun l _ ↦ ?_
    by_cases hlh : l = h
    · subst hlh; rw [hvh, map_zero, cyclicShift_iterate_zero, smul_zero]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ (c l) (Submodule.subset_span ⟨l, hlh, rfl⟩)
  · let i₀ : ℕ := j.val - k; have hi₀ : i₀ < n - k := by omega
    obtain ⟨c₀, hc₀_ne, hc₀⟩ := cyclicOrbit_component_mem_span F E ι n hn v hk0 hkn hi₀
    have hki₀ : (k : ZMod n) + (i₀ : ZMod n) = j := by
      rw [← Nat.cast_add, show k + i₀ = j.val by omega, ZMod.natCast_zmod_val]
    rw [hki₀, hvj, map_zero] at hc₀
    obtain ⟨h, hch⟩ : ∃ h : Fin k, c₀ h ≠ 0 := by
      by_contra hall; push Not at hall; exact hc₀_ne (funext hall)
    let d : Fin k → E := fun l ↦ (qFrob F E)^[n - (i₀ + 1)] (c₀ l)
    have hrel_k1 : ∑ l : Fin k, d l • (cyclicShift F E ι n)^[k - 1 - l.val]
        (coordEmbed E ι n (l.val : ZMod n) (v (l.val : ZMod n))) = 0 := by
      have h0 := congrArg ((cyclicShift F E ι n)^[n - (i₀ + 1)]) hc₀.symm
      rw [cyclicShift_iterate_zero, cyclicShift_iterate_sum] at h0
      refine (Finset.sum_congr rfl fun l _ ↦ ?_).symm.trans h0
      rw [cyclicShift_iterate_smul, ← Function.iterate_add_apply,
        show n - (i₀ + 1) + (k + i₀ - l.val) = n + (k - 1 - l.val) by omega,
        add_comm n, Function.iterate_add_apply, cyclicShift_iterate_eq_id F E ι n hn]
    have hdh : d h ≠ 0 := fun hd0 ↦ hch ((qFrob_iterate_eq_zero_iff F E (n - (i₀ + 1))).mp hd0)
    have hsolve_k1 : (cyclicShift F E ι n)^[k - 1 - h.val]
          (coordEmbed E ι n (h.val : ZMod n) (v (h.val : ZMod n))) =
        ∑ l ∈ Finset.univ.erase h, (-(d h)⁻¹ * d l) • (cyclicShift F E ι n)^[k - 1 - l.val]
          (coordEmbed E ι n (l.val : ZMod n) (v (l.val : ZMod n))) := by
      have hsplit := hrel_k1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)] at hsplit
      calc (cyclicShift F E ι n)^[k - 1 - h.val]
            (coordEmbed E ι n (h.val : ZMod n) (v (h.val : ZMod n)))
        _ = (d h)⁻¹ • -(∑ l ∈ Finset.univ.erase h, d l • (cyclicShift F E ι n)^[k - 1 - l.val]
            (coordEmbed E ι n (l.val : ZMod n) (v (l.val : ZMod n)))) := by
            rw [← eq_neg_of_add_eq_zero_left hsplit, inv_smul_smul₀ hdh]
        _ = _ := by
            rw [smul_neg, ← neg_smul, Finset.smul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul]
    refine ⟨h, fun i hi ↦ ?_, by
      rw [hsolve_k1]
      exact Submodule.sum_mem _ fun l hl ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, Finset.ne_of_mem_erase hl, rfl⟩)⟩
    have hterm_h : (cyclicShift F E ι n)^[k + i - h.val]
          (coordEmbed E ι n (h.val : ZMod n) (v (h.val : ZMod n))) ∈
        Submodule.span E {w | ∃ l : Fin k, l ≠ h ∧ w = (cyclicShift F E ι n)^[k + i - l.val]
          (coordEmbed E ι n (l.val : ZMod n) (v (l.val : ZMod n)))} := by
      have hstep := congrArg ((cyclicShift F E ι n)^[i + 1]) hsolve_k1
      rw [← Function.iterate_add_apply, cyclicShift_iterate_sum,
        show i + 1 + (k - 1 - h.val) = k + i - h.val by omega] at hstep
      rw [hstep]; refine Submodule.sum_mem _ fun l hl ↦ ?_
      rw [cyclicShift_iterate_smul, ← Function.iterate_add_apply,
        show i + 1 + (k - 1 - l.val) = k + i - l.val by omega]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, Finset.ne_of_mem_erase hl, rfl⟩)
    obtain ⟨c, _, hc⟩ := cyclicOrbit_component_mem_span F E ι n hn v hk0 hkn hi
    rw [hc]; refine Submodule.sum_mem _ fun l _ ↦ ?_
    by_cases hlh : l = h
    · subst hlh; exact Submodule.smul_mem _ (c l) hterm_h
    · exact Submodule.smul_mem _ (c l) (Submodule.subset_span ⟨l, hlh, rfl⟩)

end CyclicOrbitDependence

/-! ### 5. Concrete Nontrivial Witnesses on `GaloisField 2 2` over `ZMod 2` -/

section Witnesses

/-- Positive witness: `GaloisField 2 2` over `ZMod 2` carries a nonzero vector in
`fixedSubspaceOne`. -/
theorem exists_nonzero_mem_fixedSubspaceOne_galoisField_two_two :
    ∃ v : ZMod 2 → (Fin 2 → GaloisField 2 2),
      v ≠ 0 ∧ v ∈ fixedSubspaceOne (ZMod 2) (GaloisField 2 2) (Fin 2) 2 := by
  have hn : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  refine ⟨(cyclicEmbed (ZMod 2) (GaloisField 2 2) (Fin 2) 2 hn (fun _ ↦ 1) : _),
    ?_, (cyclicEmbed (ZMod 2) (GaloisField 2 2) (Fin 2) 2 hn (fun _ ↦ 1)).property⟩
  intro h0; have h00 := congrFun (congrFun h0 0) 0
  rw [cyclicEmbed_apply, ZMod.val_zero, Function.iterate_zero_apply] at h00; exact one_ne_zero h00

/-- Negative witness: `coordEmbed 0 (fun _ ↦ 1)` is not fixed by `cyclicShift`. -/
theorem exists_notMem_fixedSubspaceOne_galoisField_two_two :
    ∃ v : ZMod 2 → (Fin 2 → GaloisField 2 2),
      v ∉ fixedSubspaceOne (ZMod 2) (GaloisField 2 2) (Fin 2) 2 := by
  refine ⟨coordEmbed (GaloisField 2 2) (Fin 2) 2 0 (fun _ ↦ 1), ?_⟩
  rw [mem_fixedSubspaceOne_iff]; intro hfix; have h10 := congrFun (congrFun hfix 1) 0
  rw [cyclicShift_apply, sub_self, coordEmbed_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : ZMod 2) ≠ 0), Pi.zero_apply] at h10; simp at h10

/-- Positive spread witness: `desarguesianSpread` is an `IsSpread 2` on `fixedSubspaceOne`. -/
theorem isSpread_desarguesianSpread_galoisField_two_two :
    IsSpread 2 (desarguesianSpread (ZMod 2) (GaloisField 2 2) (Fin 2) 2
      (GaloisField.finrank 2 two_ne_zero)) :=
  isSpread_desarguesianSpread (ZMod 2) (GaloisField 2 2) (Fin 2) 2
    (GaloisField.finrank 2 two_ne_zero)

/-- Negative spread witness: the empty family of subspaces is not a spread. -/
theorem not_isSpread_empty_fixedSubspaceOne_galoisField_two_two :
    ¬ IsSpread 2 (∅ : Set (Submodule (ZMod 2)
        (fixedSubspaceOne (ZMod 2) (GaloisField 2 2) (Fin 2) 2))) := by
  intro hsp
  obtain ⟨v, hv0, hvfix⟩ := exists_nonzero_mem_fixedSubspaceOne_galoisField_two_two
  obtain ⟨_, hmem, _⟩ := hsp.2 ⟨v, hvfix⟩ (fun h ↦ hv0 (congrArg Subtype.val h)); exact hmem

/-- Active witness for the cyclic $\sigma$-orbit linear dependence lemma with `k = 1 < 2`. -/
theorem exists_cyclicOrbitSpan_finrank_one_galoisField_two_two :
    ∃ v : ZMod 2 → (Fin 2 → GaloisField 2 2),
      Module.finrank (GaloisField 2 2)
        (cyclicOrbitSpan (ZMod 2) (GaloisField 2 2) (Fin 2) 2 v) = 1 := by
  obtain ⟨v, hv0, hvfix⟩ := exists_nonzero_mem_fixedSubspaceOne_galoisField_two_two
  refine ⟨v, ?_⟩
  have hiter : ∀ k : ℕ, (cyclicShift (ZMod 2) (GaloisField 2 2) (Fin 2) 2)^[k] v = v := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hvfix
  have hspan : cyclicOrbitSpan (ZMod 2) (GaloisField 2 2) (Fin 2) 2 v = (GaloisField 2 2 ∙ v) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ((Submodule.span_singleton_le_iff_mem v _).mpr
      (Submodule.subset_span ⟨⟨0, Nat.two_pos⟩, rfl⟩))
    rintro _ ⟨i, rfl⟩; dsimp only; rw [hiter i.val]; exact Submodule.mem_span_singleton_self v
  rw [hspan, finrank_span_singleton hv0]

end Witnesses

end Projectivization
