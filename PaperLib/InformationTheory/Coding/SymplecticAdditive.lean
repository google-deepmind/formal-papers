module

public import PaperLib.InformationTheory.Coding.PrescribedDistance
public import TauCeti.FieldTheory.Finite.Four
public import TauCeti.InformationTheory.Coding.Additive.WeightEnumerator

/-!
# Quaternary Symplectic Additive Codes, Additive Monomial Equivalence, and Type II Parity

This module develops trace-Hermitian symplectic duality, additive monomial equivalence, and Type II
versus Type I parity theory for additive codes,

## Main declarations

* `TauCeti.AdditiveCode.traceInnerProd`,
  `TauCeti.AdditiveCode.algebraMap_sum_trace_mul_sq_eq_traceInnerProd`,
  `TauCeti.AdditiveCode.exists_traceInnerProd_ne_zero`,
  `TauCeti.AdditiveCode.charP_two_of_natCard_eq_four`.
* `TauCeti.AdditiveCode.symplecticDual`, `TauCeti.AdditiveCode.IsSymplecticSelfOrthogonal`,
  `TauCeti.AdditiveCode.IsSymplecticSelfDual`,
  `TauCeti.AdditiveCode.natCard_mul_natCard_symplecticDual`,
  `TauCeti.AdditiveCode.symplecticDual_symplecticDual`, `TauCeti.AdditiveCode.symplecticDual_top`,
  `TauCeti.AdditiveCode.IsSymplecticSelfDual.natCard_eq`,
  `TauCeti.AdditiveCode.isSymplecticSelfDual_of_isSymplecticSelfOrthogonal_of_natCard_eq`.
* `TauCeti.AdditiveCode.additiveMonomialEquiv`,
  `TauCeti.AdditiveCode.coe_additiveMonomialEquiv_eq_hammingIsometry`,
  `TauCeti.AdditiveCode.traceInnerProd_additiveMonomialEquiv`,
  `TauCeti.AdditiveCode.mapAdditiveMonomial`, `TauCeti.AdditiveCode.IsAdditiveEquivalent`,
  `TauCeti.AdditiveCode.symplecticDual_mapAdditiveMonomial`.
* `TauCeti.AdditiveCode.IsTypeII`, `TauCeti.AdditiveCode.IsTypeI`,
  `TauCeti.AdditiveCode.even_hammingNorm_add_iff_of_traceInnerProd_eq_zero`,
  `TauCeti.AdditiveCode.forall_even_hammingNorm_closure_of_traceInnerProd_eq_zero`,
  `TauCeti.AdditiveCode.IsTypeII.even_card`, `TauCeti.AdditiveCode.quaternaryK2Code`,
  `TauCeti.AdditiveCode.quaternaryTypeIFinOne`, `TauCeti.AdditiveCode.quaternaryTypeIFinTwo`,
  `TauCeti.AdditiveCode.quaternaryProperSelfOrthCode`.

## References

* Padmapani Seneviratne, Hannah Cuff, Alexandra Koletsos, Kerry Seekamp, Adrian Thananopavarn,
  *New Qubit Codes from Multidimensional Circulant Graphs*, arXiv:2309.01798 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace TauCeti.AdditiveCode

/-! ### Trace-Hermitian symplectic inner product -/

section Semiring
variable {F ι : Type*} [Semiring F] [Fintype ι]

/-- The trace-Hermitian symplectic inner product $\sum_{i \in \iota} (u_i v_i^2 + u_i^2 v_i)$ on
words in `ι → F`. -/
def traceInnerProd (u v : ι → F) : F := ∑ i, (u i * v i ^ 2 + u i ^ 2 * v i)

theorem traceInnerProd_def (u v : ι → F) :
    traceInnerProd u v = ∑ i, (u i * v i ^ 2 + u i ^ 2 * v i) := by rfl

@[simp, grind =] theorem traceInnerProd_zero_left (v : ι → F) :
    traceInnerProd (0 : ι → F) v = 0 := by simp [traceInnerProd_def]

@[simp, grind =] theorem traceInnerProd_zero_right (u : ι → F) :
    traceInnerProd u (0 : ι → F) = 0 := by simp [traceInnerProd_def]

/-- Pairing `Pi.single i a` on the left extracts coordinate `i`. -/
@[simp] theorem traceInnerProd_single_left [DecidableEq ι] (i : ι) (a : F) (v : ι → F) :
    traceInnerProd (Pi.single i a) v = a * v i ^ 2 + a ^ 2 * v i := by
  rw [traceInnerProd_def, Finset.sum_eq_single i]; · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Pairing `Pi.single i b` on the right extracts coordinate `i`. -/
@[simp] theorem traceInnerProd_single_right [DecidableEq ι] (u : ι → F) (i : ι) (b : F) :
    traceInnerProd u (Pi.single i b) = u i * b ^ 2 + u i ^ 2 * b := by
  rw [traceInnerProd_def, Finset.sum_eq_single i]; · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi
end Semiring

section CommSemiring
variable {F ι : Type*} [CommSemiring F] [Fintype ι]
/-- `traceInnerProd` is symmetric over any commutative semiring. -/
theorem traceInnerProd_comm (u v : ι → F) : traceInnerProd u v = traceInnerProd v u := by
  rw [traceInnerProd_def, traceInnerProd_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
end CommSemiring

section CharTwoSemiring
variable {F ι : Type*} [CommSemiring F] [CharP F 2] [Fintype ι]

/-- In characteristic two, `traceInnerProd` is additive in its first argument. -/
theorem traceInnerProd_add_left (u₁ u₂ v : ι → F) :
    traceInnerProd (u₁ + u₂) v = traceInnerProd u₁ v + traceInnerProd u₂ v := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [traceInnerProd_def, traceInnerProd_def, traceInnerProd_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.add_apply, add_sq, h2]; ring

/-- In characteristic two, `traceInnerProd` is additive in its second argument. -/
theorem traceInnerProd_add_right (u v₁ v₂ : ι → F) :
    traceInnerProd u (v₁ + v₂) = traceInnerProd u v₁ + traceInnerProd u v₂ := by
  rw [traceInnerProd_comm, traceInnerProd_add_left,
    traceInnerProd_comm v₁ u, traceInnerProd_comm v₂ u]

/-- In characteristic two, `traceInnerProd` is alternating (`u * u = 0`). -/
@[simp, grind =] theorem traceInnerProd_self (u : ι → F) : traceInnerProd u u = 0 := by
  rw [traceInnerProd_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [show u i * u i ^ 2 = u i ^ 3 by ring, show u i ^ 2 * u i = u i ^ 3 by ring]
  exact CharTwo.add_self_eq_zero (u i ^ 3)
end CharTwoSemiring

section CharTwoRing
variable {F ι : Type*} [CommRing F] [CharP F 2] [Fintype ι]
@[simp] theorem traceInnerProd_neg_left (u v : ι → F) :
    traceInnerProd (-u) v = traceInnerProd u v := by
  simp_rw [traceInnerProd_def, Pi.neg_apply, CharTwo.neg_eq]

@[simp] theorem traceInnerProd_neg_right (u v : ι → F) :
    traceInnerProd u (-v) = traceInnerProd u v := by
  simp_rw [traceInnerProd_def, Pi.neg_apply, CharTwo.neg_eq]
end CharTwoRing

section FourField
/-- Every field of cardinality four has characteristic two. -/
theorem charP_two_of_natCard_eq_four {F : Type*} [Field F] (hF : Nat.card F = 4) : CharP F 2 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype F := Fintype.ofFinite F
  exact charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hF : _ = 2 ^ 2)

private lemma pow_three_eq_one_of_natCard_eq_four {F : Type*} [Field F] (hF : Nat.card F = 4)
    {a : F} (ha : a ≠ 0) : a ^ 3 = 1 := by
  by_cases ha1 : a = 1; · subst ha1; norm_num
  exact pow_three_eq_one_of_sq_add_self_add_one_eq_zero
    ((sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).mpr ⟨ha, ha1⟩)

private lemma pow_four_eq_self_of_natCard_eq_four {F : Type*} [Field F] (hF : Nat.card F = 4)
    (a : F) : a ^ 4 = a := by
  by_cases ha : a = 0; · subst ha; norm_num
  rw [show a ^ 4 = a ^ 3 * a by ring, pow_three_eq_one_of_natCard_eq_four hF ha, one_mul]

private lemma mul_sq_add_sq_mul_eq_zero_of_eq_or_zero {F : Type*} [Field F] (hF : Nat.card F = 4)
    {a b : F} (h : a = 0 ∨ b = 0 ∨ a = b) : a * b ^ 2 + a ^ 2 * b = 0 := by
  have _ : CharP F 2 := charP_two_of_natCard_eq_four hF
  rcases h with rfl | rfl | rfl; · simp
  · simp
  · rw [show a * a ^ 2 = a ^ 3 by ring, show a ^ 2 * a = a ^ 3 by ring]
    exact CharTwo.add_self_eq_zero (a ^ 3)

private lemma mul_sq_add_sq_mul_eq_one_of_ne {F : Type*} [Field F] (hF : Nat.card F = 4)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) : a * b ^ 2 + a ^ 2 * b = 1 := by
  have _ : CharP F 2 := charP_two_of_natCard_eq_four hF
  let z : F := a⁻¹ * b
  have hz : z ^ 2 + z + 1 = 0 := (sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).mpr
    ⟨mul_ne_zero (inv_ne_zero ha) hb, fun h ↦ hab ((inv_mul_eq_one₀ ha).mp h)⟩
  have ha3 : a ^ 3 = 1 := pow_three_eq_one_of_natCard_eq_four hF ha
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [(mul_inv_cancel_left₀ ha b).symm]; linear_combination (z ^ 2 + z) * ha3 + hz - h2

/-- Over a field `F` of order four viewed as a `ZMod 2`-algebra, `traceInnerProd u v` equals the
embedded sum of coordinatewise traces $\sum_i \mathrm{Tr}_{F / \mathbb{F}_2}(u_i v_i^2)$. -/
theorem algebraMap_sum_trace_mul_sq_eq_traceInnerProd {F ι : Type*} [Field F] [Algebra (ZMod 2) F]
    [Fintype ι] (hF : Nat.card F = 4) (u v : ι → F) :
    algebraMap (ZMod 2) F (∑ i, Algebra.trace (ZMod 2) F (u i * v i ^ 2)) = traceInnerProd u v := by
  rw [map_sum, traceInnerProd_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [algebraMap_trace_eq_add_sq_of_natCard_eq_four hF,
    show (u i * v i ^ 2) ^ 2 = u i ^ 2 * v i ^ 4 by ring,
    pow_four_eq_self_of_natCard_eq_four hF (v i)]

/-- **Nondegeneracy of `traceInnerProd` over a field of order four**: every nonzero word `u` pairs
nontrivially with some word `v`. -/
theorem exists_traceInnerProd_ne_zero {F ι : Type*} [Field F] [Fintype ι]
    (hF : Nat.card F = 4) {u : ι → F} (hu : u ≠ 0) : ∃ v : ι → F, traceInnerProd u v ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF
  have hω01 := (sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF).mp hω
  let b : F := u i * ω
  have hub : u i ≠ b := fun h ↦ hω01.2 (mul_right_injective₀ hi (by simpa [b] using h.symm))
  refine ⟨Pi.single i b, ?_⟩
  rw [traceInnerProd_single_right, mul_sq_add_sq_mul_eq_one_of_ne hF hi (mul_ne_zero hi hω01.1) hub]
  exact one_ne_zero
end FourField

/-! ### Symplectic dual, self-orthogonality, and self-duality of additive codes -/

section CharTwoRing
variable {F ι : Type*} [CommRing F] [CharP F 2] [Fintype ι]

/-- The symplectic dual $C^* = \{u \in F^\iota : \forall c \in C,\; u * c = 0\}$ of an additive
code $C$ over a commutative ring of characteristic two. -/
def symplecticDual (C : AdditiveCode F ι) : AdditiveCode F ι where
  carrier := {u | ∀ c ∈ C, traceInnerProd u c = 0}
  zero_mem' c _ := traceInnerProd_zero_left c
  add_mem' {u v} hu hv c hc := by rw [traceInnerProd_add_left, hu c hc, hv c hc, add_zero]
  neg_mem' {u} hu c hc := by rw [traceInnerProd_neg_left, hu c hc]

theorem symplecticDual_def (C : AdditiveCode F ι) :
    symplecticDual C =
      { carrier := {u | ∀ c ∈ C, traceInnerProd u c = 0}
        zero_mem' := fun c _ ↦ traceInnerProd_zero_left c
        add_mem' := fun {u v} hu hv c hc ↦ by
          rw [traceInnerProd_add_left, hu c hc, hv c hc, add_zero]
        neg_mem' := fun {u} hu c hc ↦ by rw [traceInnerProd_neg_left, hu c hc] } := by rfl

@[simp, grind =] theorem mem_symplecticDual_iff {C : AdditiveCode F ι} {u : ι → F} :
    u ∈ symplecticDual C ↔ ∀ c ∈ C, traceInnerProd u c = 0 := by rfl

/-- The symplectic dual of the zero additive code is the full word space. -/
@[simp] theorem symplecticDual_bot : symplecticDual (⊥ : AdditiveCode F ι) = ⊤ := by ext u; simp

/-- Symplectic duality reverses inclusion of additive codes. -/
theorem symplecticDual_antitone : Antitone (symplecticDual (F := F) (ι := ι)) :=
  fun _ _ hCD _ hu c hc ↦ hu c (hCD hc)

/-- Every additive code is contained in its double symplectic dual. -/
theorem le_symplecticDual_symplecticDual (C : AdditiveCode F ι) :
    C ≤ symplecticDual (symplecticDual C) :=
  fun c hc u hu ↦ (traceInnerProd_comm c u).trans (hu c hc)

/-- The symplectic dual of a join of additive codes is the intersection of their symplectic
duals. -/
@[simp] theorem symplecticDual_sup (C D : AdditiveCode F ι) :
    symplecticDual (C ⊔ D) = symplecticDual C ⊓ symplecticDual D := by
  ext u
  let φ : (ι → F) →+ F := ⟨⟨traceInnerProd u, traceInnerProd_zero_right u⟩,
    traceInnerProd_add_right u⟩
  have hmem (E : AdditiveCode F ι) : u ∈ symplecticDual E ↔ E ≤ φ.ker := Iff.rfl
  rw [hmem, AddSubgroup.mem_inf, hmem, hmem, sup_le_iff]

/-- An additive code is symplectic self-orthogonal if $C \le C^*$. -/
def IsSymplecticSelfOrthogonal (C : AdditiveCode F ι) : Prop := C ≤ symplecticDual C

theorem isSymplecticSelfOrthogonal_def (C : AdditiveCode F ι) :
    IsSymplecticSelfOrthogonal C = (C ≤ symplecticDual C) := by rfl

@[simp, grind =] theorem isSymplecticSelfOrthogonal_iff {C : AdditiveCode F ι} :
    IsSymplecticSelfOrthogonal C ↔ C ≤ symplecticDual C := by rfl

theorem isSymplecticSelfOrthogonal_iff_forall {C : AdditiveCode F ι} :
    IsSymplecticSelfOrthogonal C ↔ ∀ u ∈ C, ∀ v ∈ C, traceInnerProd u v = 0 := by
  rw [isSymplecticSelfOrthogonal_iff]
  exact ⟨fun h _ hu v hv ↦ mem_symplecticDual_iff.mp (h hu) v hv,
    fun h _ hu ↦ mem_symplecticDual_iff.mpr (h _ hu)⟩

/-- An additive code is symplectic self-dual if $C = C^*$. -/
def IsSymplecticSelfDual (C : AdditiveCode F ι) : Prop := C = symplecticDual C

theorem isSymplecticSelfDual_def (C : AdditiveCode F ι) :
    IsSymplecticSelfDual C = (C = symplecticDual C) := by rfl

@[simp, grind =] theorem isSymplecticSelfDual_iff {C : AdditiveCode F ι} :
    IsSymplecticSelfDual C ↔ C = symplecticDual C := by rfl

/-- Every symplectic self-dual additive code is symplectic self-orthogonal. -/
theorem IsSymplecticSelfDual.isSymplecticSelfOrthogonal {C : AdditiveCode F ι}
    (hC : IsSymplecticSelfDual C) : IsSymplecticSelfOrthogonal C :=
  isSymplecticSelfOrthogonal_iff.mpr (isSymplecticSelfDual_iff.mp hC).le
end CharTwoRing

section FourFieldDuality
variable {F ι : Type*} [Field F] [CharP F 2] [Fintype ι]
private def toZModTwoSubmodule [Module (ZMod 2) F] (C : AdditiveCode F ι) :
    Submodule (ZMod 2) (ι → F) where
  carrier := C
  zero_mem' := C.zero_mem
  add_mem' := C.add_mem
  smul_mem' a _ hx := by
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) a with rfl | rfl
    · rw [zero_smul]; exact C.zero_mem
    · rwa [one_smul]

private def mkZModTwoLinear {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod 2) M] [Module (ZMod 2) N] (f : M → N) (hf0 : f 0 = 0)
    (hf : ∀ x y, f (x + y) = f x + f y) : M →ₗ[ZMod 2] N where
  toFun := f
  map_add' := hf
  map_smul' a x := by
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) a with rfl | rfl
    · rw [zero_smul, hf0, RingHom.id_apply, zero_smul]
    · rw [one_smul, RingHom.id_apply, one_smul]

private lemma natCard_eq_two_pow_finrank {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
  let _ : Fintype V := Fintype.ofFinite V
  simpa [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := V)

/-- **Cardinality duality law over a field of order four**: $\lvert C\rvert \cdot \lvert C^*\rvert =
4^{\lvert\iota\rvert}$. -/
theorem natCard_mul_natCard_symplecticDual (hF : Nat.card F = 4) (C : AdditiveCode F ι) :
    Nat.card C * Nat.card (symplecticDual C) = 4 ^ Fintype.card ι := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have : Finite (Module.Dual (ZMod 2) (ι → F)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let trPair : (ι → F) →ₗ[ZMod 2] Module.Dual (ZMod 2) (ι → F) :=
    mkZModTwoLinear
      (fun u ↦ mkZModTwoLinear (fun v ↦ ∑ i, Algebra.trace (ZMod 2) F (u i * v i ^ 2)) (by simp)
        fun v₁ v₂ ↦ by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Pi.add_apply, add_sq, h2, zero_mul, zero_mul, add_zero, mul_add, map_add])
      (LinearMap.ext fun _ ↦ by simp [mkZModTwoLinear])
      fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.add_apply, mkZModTwoLinear, LinearMap.coe_mk, AddHom.coe_mk,
          ← Finset.sum_add_distrib, Pi.add_apply, add_mul, map_add]
  have hinj_alg : Function.Injective (algebraMap (ZMod 2) F) := RingHom.injective _
  have htr_inj : Function.Injective trPair := by
    rw [injective_iff_map_eq_zero]; intro u hu; by_contra hu0
    obtain ⟨v, hv⟩ := exists_traceInnerProd_ne_zero hF hu0
    have huv : trPair u v = 0 := by rw [hu]; rfl
    exact hv ((algebraMap_sum_trace_mul_sq_eq_traceInnerProd hF u v).symm.trans
      (by simpa [trPair, mkZModTwoLinear] using congrArg (algebraMap (ZMod 2) F) huv))
  have hcard_dual : Nat.card (Module.Dual (ZMod 2) (ι → F)) = Nat.card (ι → F) := by
    rw [natCard_eq_two_pow_finrank (V := Module.Dual (ZMod 2) (ι → F)),
      natCard_eq_two_pow_finrank (V := ι → F), Subspace.dual_finrank_eq]
  let e : (ι → F) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (ι → F) := LinearEquiv.ofBijective trPair
    ((Nat.bijective_iff_injective_and_card trPair).mpr ⟨htr_inj, hcard_dual.symm⟩)
  let C' : Submodule (ZMod 2) (ι → F) := toZModTwoSubmodule C
  let D' : Submodule (ZMod 2) (ι → F) := toZModTwoSubmodule (symplecticDual C)
  have hD'_eq : D' = C'.dualAnnihilator.map e.symm.toLinearMap := by
    ext u; rw [Submodule.mem_map_equiv]; change u ∈ symplecticDual C ↔ e u ∈ C'.dualAnnihilator
    rw [mem_symplecticDual_iff, Submodule.mem_dualAnnihilator]
    refine forall_congr' fun c ↦ imp_congr_right fun _ ↦ ?_
    rw [← algebraMap_sum_trace_mul_sq_eq_traceInnerProd hF u c,
      ← map_zero (algebraMap (ZMod 2) F), hinj_alg.eq_iff]; rfl
  have hdim_sum : Module.finrank (ZMod 2) C' + Module.finrank (ZMod 2) D' =
      Module.finrank (ZMod 2) (ι → F) := by
    rw [hD'_eq, e.symm.finrank_map_eq, Subspace.finrank_add_finrank_dualAnnihilator_eq]
  have hC_eq : Nat.card C = Nat.card C' := rfl
  have hD_eq : Nat.card (symplecticDual C) = Nat.card D' := rfl
  rw [hC_eq, hD_eq, natCard_eq_two_pow_finrank (V := C'), natCard_eq_two_pow_finrank (V := D'),
    ← pow_add, hdim_sum, ← natCard_eq_two_pow_finrank (V := ι → F), Nat.card_fun, hF,
    Nat.card_eq_fintype_card]

/-- **Symplectic double duality over a field of order four**: $(C^*)^* = C$. -/
theorem symplecticDual_symplecticDual (hF : Nat.card F = 4) (C : AdditiveCode F ι) :
    symplecticDual (symplecticDual C) = C := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  symm; apply AddSubgroup.eq_of_le_of_card_ge (le_symplecticDual_symplecticDual C)
  have h₁ := natCard_mul_natCard_symplecticDual hF C
  have h₂ := natCard_mul_natCard_symplecticDual hF (symplecticDual C); rw [mul_comm] at h₂
  exact (Nat.mul_right_cancel (Nat.card_pos (α := symplecticDual C)) (h₁.trans h₂.symm)).symm.le

/-- Over a field of order four, the symplectic dual of the full word space is the zero code. -/
theorem symplecticDual_top (hF : Nat.card F = 4) :
    symplecticDual (⊤ : AdditiveCode F ι) = ⊥ := by
  rw [← symplecticDual_bot, symplecticDual_symplecticDual hF]

/-- Every symplectic self-dual additive code over a field of order four has cardinality
$2^{\lvert\iota\rvert}$. -/
theorem IsSymplecticSelfDual.natCard_eq (hF : Nat.card F = 4) {C : AdditiveCode F ι}
    (hC : IsSymplecticSelfDual C) : Nat.card C = 2 ^ Fintype.card ι := by
  have hmul := natCard_mul_natCard_symplecticDual hF C; rw [← hC] at hmul
  exact Nat.mul_self_inj.mp (hmul.trans (by rw [← mul_pow]; norm_num))

/-- A symplectic self-orthogonal additive code over a field of order four of cardinality
$2^{\lvert\iota\rvert}$ is symplectic self-dual. -/
theorem isSymplecticSelfDual_of_isSymplecticSelfOrthogonal_of_natCard_eq
    (hF : Nat.card F = 4) {C : AdditiveCode F ι} (hSO : IsSymplecticSelfOrthogonal C)
    (hcard : Nat.card C = 2 ^ Fintype.card ι) : IsSymplecticSelfDual C := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  rw [isSymplecticSelfDual_iff]; apply AddSubgroup.eq_of_le_of_card_ge hSO
  have hmul := natCard_mul_natCard_symplecticDual hF C; rw [hcard] at hmul
  have hpow : 2 ^ Fintype.card ι * 2 ^ Fintype.card ι = 4 ^ Fintype.card ι := by
    rw [← mul_pow]; norm_num
  have hdual : Nat.card (symplecticDual C) = 2 ^ Fintype.card ι :=
    Nat.mul_left_cancel (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))) (hmul.trans hpow.symm)
  omega
end FourFieldDuality

/-! ### Additive monomial equivalences -/

section AdditiveMonomial
variable {A B E ι κ μ : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup E]

/-- The additive monomial equivalence `(ι → A) ≃+ (κ → B)` induced by a coordinate bijection
`e : κ ≃ ι` and coordinatewise additive group isomorphisms `τ : κ → (A ≃+ B)`. -/
def additiveMonomialEquiv (e : κ ≃ ι) (τ : κ → (A ≃+ B)) : (ι → A) ≃+ (κ → B) where
  toFun x j := τ j (x (e j))
  invFun y i := (τ (e.symm i)).symm (y (e.symm i))
  left_inv x := by ext i; simp
  right_inv y := by ext j; simp
  map_add' x y := by ext j; simp

theorem additiveMonomialEquiv_def (e : κ ≃ ι) (τ : κ → (A ≃+ B)) :
    additiveMonomialEquiv e τ =
      { toFun := fun x j ↦ τ j (x (e j))
        invFun := fun y i ↦ (τ (e.symm i)).symm (y (e.symm i))
        left_inv := fun x ↦ by ext i; simp
        right_inv := fun y ↦ by ext j; simp
        map_add' := fun x y ↦ by ext j; simp } := by rfl

@[simp, grind =] theorem additiveMonomialEquiv_apply (e : κ ≃ ι) (τ : κ → (A ≃+ B))
    (x : ι → A) (j : κ) : additiveMonomialEquiv e τ x j = τ j (x (e j)) := by rfl

@[simp, grind =] theorem additiveMonomialEquiv_symm_apply (e : κ ≃ ι) (τ : κ → (A ≃+ B))
    (y : κ → B) (i : ι) :
    (additiveMonomialEquiv e τ).symm y i = (τ (e.symm i)).symm (y (e.symm i)) := by rfl

@[simp] theorem additiveMonomialEquiv_refl :
    additiveMonomialEquiv (Equiv.refl ι) (fun _ : ι ↦ AddEquiv.refl A) =
      AddEquiv.refl (ι → A) := by ext; rfl

/-- Composition of two additive monomial equivalences is an additive monomial equivalence. -/
theorem additiveMonomialEquiv_trans (e₁ : κ ≃ ι) (τ₁ : κ → (A ≃+ B))
    (e₂ : μ ≃ κ) (τ₂ : μ → (B ≃+ E)) :
    (additiveMonomialEquiv e₁ τ₁).trans (additiveMonomialEquiv e₂ τ₂) =
      additiveMonomialEquiv (e₂.trans e₁) (fun k ↦ (τ₁ (e₂ k)).trans (τ₂ k)) := by ext; rfl

/-- Coercion bridge from `additiveMonomialEquiv` to `hammingIsometry`. -/
theorem coe_additiveMonomialEquiv_eq_hammingIsometry (e : κ ≃ ι) (τ : κ → (A ≃+ B)) :
    ⇑(additiveMonomialEquiv e τ) = ⇑(hammingIsometry e fun j ↦ (τ j).toEquiv) := by rfl

/-- Every additive monomial equivalence preserves Hamming weight. -/
@[simp] theorem hammingNorm_additiveMonomialEquiv [Fintype ι] [Fintype κ]
    [DecidableEq A] [DecidableEq B] (e : κ ≃ ι) (τ : κ → (A ≃+ B)) (x : ι → A) :
    hammingNorm (additiveMonomialEquiv e τ x) = hammingNorm x :=
  hammingNorm_hammingIsometry e (fun j ↦ (τ j).toEquiv) (fun j ↦ map_zero (τ j)) x

/-- Every additive monomial equivalence preserves Hamming distance. -/
@[simp] theorem hammingDist_additiveMonomialEquiv [Fintype ι] [Fintype κ]
    [DecidableEq A] [DecidableEq B] (e : κ ≃ ι) (τ : κ → (A ≃+ B)) (x y : ι → A) :
    hammingDist (additiveMonomialEquiv e τ x) (additiveMonomialEquiv e τ y) = hammingDist x y :=
  hammingDist_hammingIsometry e (fun j ↦ (τ j).toEquiv) x y
end AdditiveMonomial

section FourFieldAdditiveMonomial
private lemma addEquiv_mul_sq_add_sq_mul_eq_of_natCard_eq_four {F : Type*} [Field F]
    (hF : Nat.card F = 4) (σ : F ≃+ F) (a b : F) :
    σ a * σ b ^ 2 + σ a ^ 2 * σ b = a * b ^ 2 + a ^ 2 * b := by
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  by_cases hab : a = b
  · subst hab
    rw [mul_sq_add_sq_mul_eq_zero_of_eq_or_zero hF (Or.inr (Or.inr rfl)),
      mul_sq_add_sq_mul_eq_zero_of_eq_or_zero hF (Or.inr (Or.inr rfl))]
  · have hσa : σ a ≠ 0 := by rwa [← map_zero σ, σ.injective.ne_iff]
    have hσb : σ b ≠ 0 := by rwa [← map_zero σ, σ.injective.ne_iff]
    rw [mul_sq_add_sq_mul_eq_one_of_ne hF hσa hσb (σ.injective.ne hab),
      mul_sq_add_sq_mul_eq_one_of_ne hF ha hb hab]

/-- **Symplectic invariance under additive monomial equivalences over a field of order four**. -/
@[simp] theorem traceInnerProd_additiveMonomialEquiv {F ι κ : Type*} [Field F] [Fintype ι]
    [Fintype κ] (hF : Nat.card F = 4) (e : κ ≃ ι) (τ : κ → (F ≃+ F)) (u v : ι → F) :
    traceInnerProd (additiveMonomialEquiv e τ u) (additiveMonomialEquiv e τ v) =
      traceInnerProd u v := by
  rw [traceInnerProd_def, traceInnerProd_def]
  simp_rw [additiveMonomialEquiv_apply, addEquiv_mul_sq_add_sq_mul_eq_of_natCard_eq_four hF]
  exact Equiv.sum_comp e fun i ↦ u i * v i ^ 2 + u i ^ 2 * v i
end FourFieldAdditiveMonomial

section AdditiveEquivalence
variable {A B E ι κ μ : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup E]

/-- Transport an additive code along an additive monomial equivalence `(e, τ)`. -/
def mapAdditiveMonomial (C : AdditiveCode A ι) (e : κ ≃ ι) (τ : κ → (A ≃+ B)) :
    AdditiveCode B κ := C.map (additiveMonomialEquiv e τ).toAddMonoidHom

theorem mapAdditiveMonomial_def (C : AdditiveCode A ι) (e : κ ≃ ι) (τ : κ → (A ≃+ B)) :
    mapAdditiveMonomial C e τ = C.map (additiveMonomialEquiv e τ).toAddMonoidHom := by rfl

@[simp] theorem coe_mapAdditiveMonomial (C : AdditiveCode A ι) (e : κ ≃ ι) (τ : κ → (A ≃+ B)) :
    (mapAdditiveMonomial C e τ : Set (κ → B)) =
      additiveMonomialEquiv e τ '' (C : Set (ι → A)) := by
  rw [mapAdditiveMonomial_def]; exact AddSubgroup.coe_map _ _

@[simp, grind =] theorem mem_mapAdditiveMonomial_iff {C : AdditiveCode A ι} {e : κ ≃ ι}
    {τ : κ → (A ≃+ B)} {y : κ → B} :
    y ∈ mapAdditiveMonomial C e τ ↔ (additiveMonomialEquiv e τ).symm y ∈ C := by
  rw [mapAdditiveMonomial_def]; exact AddSubgroup.mem_map_equiv

@[simp] theorem mapAdditiveMonomial_refl (C : AdditiveCode A ι) :
    mapAdditiveMonomial C (Equiv.refl ι) (fun _ : ι ↦ AddEquiv.refl A) = C := by ext x; simp

theorem mapAdditiveMonomial_mapAdditiveMonomial (C : AdditiveCode A ι)
    (e₁ : κ ≃ ι) (τ₁ : κ → (A ≃+ B)) (e₂ : μ ≃ κ) (τ₂ : μ → (B ≃+ E)) :
    mapAdditiveMonomial (mapAdditiveMonomial C e₁ τ₁) e₂ τ₂ =
      mapAdditiveMonomial C (e₂.trans e₁) (fun k ↦ (τ₁ (e₂ k)).trans (τ₂ k)) := by
  rw [mapAdditiveMonomial_def, mapAdditiveMonomial_def, mapAdditiveMonomial_def,
    AddSubgroup.map_map]; rfl

theorem reindex_eq_mapAdditiveMonomial (C : AdditiveCode A ι) (e : κ ≃ ι) :
    reindex C e = mapAdditiveMonomial C e (fun _ ↦ AddEquiv.refl A) := by
  rw [reindex_def, mapAdditiveMonomial_def]; rfl

/-- Two additive codes are additively equivalent if some coordinate bijection `e` and
coordinatewise additive group isomorphisms `τ` carry one onto the other. -/
def IsAdditiveEquivalent (C : AdditiveCode A ι) (D : AdditiveCode B κ) : Prop :=
  ∃ (e : κ ≃ ι) (τ : κ → (A ≃+ B)), mapAdditiveMonomial C e τ = D

theorem isAdditiveEquivalent_def (C : AdditiveCode A ι) (D : AdditiveCode B κ) :
    IsAdditiveEquivalent C D =
      ∃ (e : κ ≃ ι) (τ : κ → (A ≃+ B)), mapAdditiveMonomial C e τ = D := by rfl

theorem isAdditiveEquivalent_iff {C : AdditiveCode A ι} {D : AdditiveCode B κ} :
    IsAdditiveEquivalent C D ↔
      ∃ (e : κ ≃ ι) (τ : κ → (A ≃+ B)), mapAdditiveMonomial C e τ = D := by rfl

@[refl] theorem IsAdditiveEquivalent.refl (C : AdditiveCode A ι) : IsAdditiveEquivalent C C :=
  ⟨Equiv.refl ι, fun _ ↦ AddEquiv.refl A, mapAdditiveMonomial_refl C⟩

@[symm] theorem IsAdditiveEquivalent.symm {C : AdditiveCode A ι} {D : AdditiveCode B κ}
    (h : IsAdditiveEquivalent C D) : IsAdditiveEquivalent D C := by
  obtain ⟨e, τ, rfl⟩ := h; refine ⟨e.symm, fun i ↦ (τ (e.symm i)).symm, ?_⟩
  rw [mapAdditiveMonomial_mapAdditiveMonomial]; convert mapAdditiveMonomial_refl C <;> (ext; simp)

@[trans] theorem IsAdditiveEquivalent.trans {C : AdditiveCode A ι} {D : AdditiveCode B κ}
    {G : AdditiveCode E μ} (h₁ : IsAdditiveEquivalent C D) (h₂ : IsAdditiveEquivalent D G) :
    IsAdditiveEquivalent C G := by
  obtain ⟨e₁, τ₁, rfl⟩ := h₁; obtain ⟨e₂, τ₂, rfl⟩ := h₂
  exact ⟨e₂.trans e₁, fun k ↦ (τ₁ (e₂ k)).trans (τ₂ k),
    (mapAdditiveMonomial_mapAdditiveMonomial C e₁ τ₁ e₂ τ₂).symm⟩

/-- Every pair of permutation-equivalent additive codes is additively equivalent. -/
theorem IsPermutationEquivalent.isAdditiveEquivalent {C : AdditiveCode A ι}
    {D : AdditiveCode A κ} (h : IsPermutationEquivalent C D) : IsAdditiveEquivalent C D := by
  obtain ⟨e, rfl⟩ := isPermutationEquivalent_iff.mp h
  exact ⟨e, fun _ ↦ AddEquiv.refl A, (reindex_eq_mapAdditiveMonomial C e).symm⟩

/-- Additively equivalent codes have the same cardinality. -/
theorem IsAdditiveEquivalent.card_eq {C : AdditiveCode A ι} {D : AdditiveCode B κ}
    (h : IsAdditiveEquivalent C D) : Nat.card C = Nat.card D := by
  obtain ⟨e, τ, rfl⟩ := h; rw [mapAdditiveMonomial_def]
  exact Nat.card_congr ((additiveMonomialEquiv e τ).addSubgroupMap C).toEquiv

/-- Additively equivalent codes have the same minimum Hamming distance. -/
theorem IsAdditiveEquivalent.hammingMinDist_eq [Fintype ι] [Fintype κ]
    [DecidableEq A] [DecidableEq B] {C : AdditiveCode A ι} {D : AdditiveCode B κ}
    (h : IsAdditiveEquivalent C D) :
    Set.hammingMinDist (C : Set (ι → A)) = Set.hammingMinDist (D : Set (κ → B)) := by
  obtain ⟨e, τ, rfl⟩ := h; rw [coe_mapAdditiveMonomial]
  exact (Set.hammingMinDist_image _ fun x _ y _ _ ↦ hammingDist_additiveMonomialEquiv e τ x y).symm

/-- Additively equivalent codes have identical weight distributions. -/
theorem IsAdditiveEquivalent.weightDistribution_eq [Fintype ι] [Fintype κ]
    [DecidableEq A] [DecidableEq B] {C : AdditiveCode A ι} {D : AdditiveCode B κ}
    (h : IsAdditiveEquivalent C D) (w : ℕ) :
    (C : Set (ι → A)).weightDistribution w = (D : Set (κ → B)).weightDistribution w := by
  obtain ⟨e, τ, rfl⟩ := h; rw [coe_mapAdditiveMonomial]
  exact (weightDistribution_image (C : Set (ι → A)) (additiveMonomialEquiv e τ).toEquiv
    (hammingNorm_additiveMonomialEquiv e τ) w).symm
end AdditiveEquivalence

section FourFieldAdditiveEquivalence
variable {F ι κ : Type*} [Field F] [CharP F 2] [Fintype ι] [Fintype κ]

/-- Over a field of order four, symplectic duality commutes with additive monomial transports. -/
@[simp] theorem symplecticDual_mapAdditiveMonomial (hF : Nat.card F = 4) (C : AdditiveCode F ι)
    (e : κ ≃ ι) (τ : κ → (F ≃+ F)) :
    symplecticDual (mapAdditiveMonomial C e τ) = mapAdditiveMonomial (symplecticDual C) e τ := by
  let Φ : (ι → F) ≃+ (κ → F) := additiveMonomialEquiv e τ
  ext w; rw [mem_symplecticDual_iff, mem_mapAdditiveMonomial_iff, mem_symplecticDual_iff]
  refine ⟨fun hw c hc ↦ ?_, fun hw y hy ↦ ?_⟩
  · have h0 := hw (Φ c) (by rw [mem_mapAdditiveMonomial_iff]; simpa [Φ] using hc)
    rw [← Φ.apply_symm_apply w] at h0
    rwa [traceInnerProd_additiveMonomialEquiv hF e τ (Φ.symm w) c] at h0
  · have h0 := hw (Φ.symm y) (mem_mapAdditiveMonomial_iff.mp hy)
    simpa [Φ] using (traceInnerProd_additiveMonomialEquiv hF e τ (Φ.symm w) (Φ.symm y)).trans h0

/-- Over a field of order four, additive equivalence preserves symplectic self-orthogonality. -/
theorem IsAdditiveEquivalent.isSymplecticSelfOrthogonal_iff (hF : Nat.card F = 4)
    {C : AdditiveCode F ι} {D : AdditiveCode F κ} (h : IsAdditiveEquivalent C D) :
    IsSymplecticSelfOrthogonal C ↔ IsSymplecticSelfOrthogonal D := by
  obtain ⟨e, τ, rfl⟩ := h
  rw [AdditiveCode.isSymplecticSelfOrthogonal_iff, AdditiveCode.isSymplecticSelfOrthogonal_iff,
    symplecticDual_mapAdditiveMonomial hF C e τ, mapAdditiveMonomial_def, mapAdditiveMonomial_def]
  exact (AddSubgroup.map_le_map_iff_of_injective
    (f := (additiveMonomialEquiv e τ).toAddMonoidHom) (additiveMonomialEquiv e τ).injective).symm

/-- Over a field of order four, additive equivalence preserves symplectic self-duality. -/
theorem IsAdditiveEquivalent.isSymplecticSelfDual_iff (hF : Nat.card F = 4)
    {C : AdditiveCode F ι} {D : AdditiveCode F κ} (h : IsAdditiveEquivalent C D) :
    IsSymplecticSelfDual C ↔ IsSymplecticSelfDual D := by
  obtain ⟨e, τ, rfl⟩ := h
  rw [AdditiveCode.isSymplecticSelfDual_iff, AdditiveCode.isSymplecticSelfDual_iff,
    symplecticDual_mapAdditiveMonomial hF C e τ, mapAdditiveMonomial_def, mapAdditiveMonomial_def]
  exact (AddSubgroup.map_injective (f := (additiveMonomialEquiv e τ).toAddMonoidHom)
    (additiveMonomialEquiv e τ).injective).eq_iff.symm
end FourFieldAdditiveEquivalence

/-! ### Type II and Type I quaternary self-dual additive codes -/

section TypeIDefs
variable {F ι : Type*} [CommRing F] [CharP F 2] [Fintype ι] [DecidableEq F]

/-- An additive code `C` is **Type II** if it is symplectic self-dual and every codeword in `C` has
even Hamming weight. -/
def IsTypeII (C : AdditiveCode F ι) : Prop :=
  IsSymplecticSelfDual C ∧ ∀ c ∈ C, Even (hammingNorm c)

theorem isTypeII_def (C : AdditiveCode F ι) :
    IsTypeII C = (IsSymplecticSelfDual C ∧ ∀ c ∈ C, Even (hammingNorm c)) := by rfl

@[simp, grind =] theorem isTypeII_iff {C : AdditiveCode F ι} :
    IsTypeII C ↔ IsSymplecticSelfDual C ∧ ∀ c ∈ C, Even (hammingNorm c) := by rfl

/-- An additive code `C` is **Type I** if it is symplectic self-dual and not Type II. -/
def IsTypeI (C : AdditiveCode F ι) : Prop := IsSymplecticSelfDual C ∧ ¬ IsTypeII C

theorem isTypeI_def (C : AdditiveCode F ι) :
    IsTypeI C = (IsSymplecticSelfDual C ∧ ¬ IsTypeII C) := by rfl

@[simp, grind =] theorem isTypeI_iff {C : AdditiveCode F ι} :
    IsTypeI C ↔ IsSymplecticSelfDual C ∧ ¬ IsTypeII C := by rfl

theorem isTypeI_iff_exists_odd {C : AdditiveCode F ι} :
    IsTypeI C ↔ IsSymplecticSelfDual C ∧ ∃ c ∈ C, Odd (hammingNorm c) := by
  rw [isTypeI_iff, isTypeII_iff]; refine and_congr_right fun hSD ↦ ?_
  simp only [hSD, true_and, not_forall, Nat.not_even_iff_odd, exists_prop]
end TypeIDefs

section TypeIIEquivalence
variable {F ι κ : Type*} [Field F] [CharP F 2] [Fintype ι] [Fintype κ] [DecidableEq F]

/-- Over a field of order four, the Type II property is invariant under additive equivalence. -/
theorem IsAdditiveEquivalent.isTypeII_iff (hF : Nat.card F = 4)
    {C : AdditiveCode F ι} {D : AdditiveCode F κ} (h : IsAdditiveEquivalent C D) :
    IsTypeII C ↔ IsTypeII D := by
  refine and_congr (h.isSymplecticSelfDual_iff hF) ?_
  obtain ⟨e, τ, rfl⟩ := h; refine ⟨fun hC d hd ↦ ?_, fun hD c hc ↦ ?_⟩
  · have hwt := hammingNorm_additiveMonomialEquiv e τ ((additiveMonomialEquiv e τ).symm d)
    rw [(additiveMonomialEquiv e τ).apply_symm_apply] at hwt
    exact hwt ▸ hC _ (mem_mapAdditiveMonomial_iff.mp hd)
  · have hd : additiveMonomialEquiv e τ c ∈ mapAdditiveMonomial C e τ := by
      rw [mem_mapAdditiveMonomial_iff]; simpa using hc
    simpa [hammingNorm_additiveMonomialEquiv] using hD _ hd

/-- Over a field of order four, the Type I property is invariant under additive equivalence. -/
theorem IsAdditiveEquivalent.isTypeI_iff (hF : Nat.card F = 4)
    {C : AdditiveCode F ι} {D : AdditiveCode F κ} (h : IsAdditiveEquivalent C D) :
    IsTypeI C ↔ IsTypeI D :=
  and_congr (h.isSymplecticSelfDual_iff hF) (not_congr (h.isTypeII_iff hF))
end TypeIIEquivalence

section ParityAndEvenLength
private lemma wtIndicator_add_zmod_two {F : Type*} [Field F] [DecidableEq F]
    [Algebra (ZMod 2) F] (hF : Nat.card F = 4) (a b : F) :
    (if a + b = 0 then (0 : ZMod 2) else 1) = (if a = 0 then 0 else 1) +
      (if b = 0 then 0 else 1) + Algebra.trace (ZMod 2) F (a * b ^ 2) := by
  have _ : CharP F 2 := charP_two_of_natCard_eq_four hF
  have hinj : Function.Injective (algebraMap (ZMod 2) F) := RingHom.injective _
  have htr : algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (a * b ^ 2)) =
      a * b ^ 2 + a ^ 2 * b := by
    rw [algebraMap_trace_eq_add_sq_of_natCard_eq_four hF,
      show (a * b ^ 2) ^ 2 = a ^ 2 * b ^ 4 by ring, pow_four_eq_self_of_natCard_eq_four hF b]
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  by_cases hab : a = b
  · subst hab
    have hsum0 : a + a = 0 := CharTwo.add_self_eq_zero a
    have htr0 : Algebra.trace (ZMod 2) F (a * a ^ 2) = 0 := hinj (by
      rw [htr, map_zero, mul_sq_add_sq_mul_eq_zero_of_eq_or_zero hF (Or.inr (Or.inr rfl))])
    simp only [ha, hsum0, htr0, ↓reduceIte]; decide
  · have hsum_ne : a + b ≠ 0 := fun h ↦ hab (CharTwo.add_eq_zero.mp h)
    have htr1 : Algebra.trace (ZMod 2) F (a * b ^ 2) = 1 := hinj (by
      rw [htr, map_one, mul_sq_add_sq_mul_eq_one_of_ne hF ha hb hab])
    simp only [ha, hb, hsum_ne, htr1, ↓reduceIte]; decide

private lemma hammingNorm_cast_zmod_two_add {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    [Algebra (ZMod 2) F] (hF : Nat.card F = 4) (u v : ι → F) :
    ((hammingNorm (u + v) : ℕ) : ZMod 2) = (hammingNorm u : ZMod 2) + (hammingNorm v : ZMod 2) +
      ∑ i, Algebra.trace (ZMod 2) F (u i * v i ^ 2) := by
  have hcast (w : ι → F) :
      ((hammingNorm w : ℕ) : ZMod 2) = ∑ i : ι, if w i = 0 then (0 : ZMod 2) else 1 := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hw : w i = 0 <;> simp [hw]
  rw [hcast (u + v), hcast u, hcast v, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ wtIndicator_add_zmod_two hF (u i) (v i)

/-- **Quadratic-refinement parity law**: over a field of order four, whenever
`traceInnerProd u v = 0`, `hammingNorm (u + v)` is even iff `hammingNorm u` and `hammingNorm v`
have the same parity. -/
theorem even_hammingNorm_add_iff_of_traceInnerProd_eq_zero {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] (hF : Nat.card F = 4) {u v : ι → F} (huv : traceInnerProd u v = 0) :
    Even (hammingNorm (u + v)) ↔ (Even (hammingNorm u) ↔ Even (hammingNorm v)) := by
  have _ : CharP F 2 := charP_two_of_natCard_eq_four hF
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have htr0 : ∑ i, Algebra.trace (ZMod 2) F (u i * v i ^ 2) = 0 := (RingHom.injective _) (by
    rw [algebraMap_sum_trace_mul_sq_eq_traceInnerProd hF u v, huv, map_zero])
  have hmod := hammingNorm_cast_zmod_two_add hF u v; rw [htr0, add_zero] at hmod
  have heven_zmod (n : ℕ) : Even n ↔ (n : ZMod 2) = 0 := by
    rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  rw [heven_zmod, heven_zmod, heven_zmod, hmod]
  generalize (hammingNorm u : ZMod 2) = a; generalize (hammingNorm v : ZMod 2) = b
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with rfl | rfl <;> decide

/-- **Generator parity closure**: over a field of order four, if `S ⊆ ι → F` consists of pairwise
symplectically orthogonal words of even Hamming weight, then every word in `AddSubgroup.closure S`
has even Hamming weight. -/
theorem forall_even_hammingNorm_closure_of_traceInnerProd_eq_zero
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] (hF : Nat.card F = 4) {S : Set (ι → F)}
    (hpair : ∀ u ∈ S, ∀ v ∈ S, traceInnerProd u v = 0) (heven : ∀ u ∈ S, Even (hammingNorm u)) :
    ∀ c ∈ AddSubgroup.closure S, Even (hammingNorm c) := by
  have _ : CharP F 2 := charP_two_of_natCard_eq_four hF
  have hSO : IsSymplecticSelfOrthogonal (AddSubgroup.closure S) := by
    rw [isSymplecticSelfOrthogonal_iff, AddSubgroup.closure_le]
    intro u hu; rw [SetLike.mem_coe, mem_symplecticDual_iff]
    let φ : (ι → F) →+ F := ⟨⟨traceInnerProd u, traceInnerProd_zero_right u⟩,
      traceInnerProd_add_right u⟩
    exact AddSubgroup.closure_le (K := φ.ker).mpr fun v hv ↦ hpair u hu v hv
  intro c hc; induction hc using AddSubgroup.closure_induction with
  | mem u hu => exact heven u hu
  | zero => simp
  | add x y hx hy ihx ihy =>
    rw [even_hammingNorm_add_iff_of_traceInnerProd_eq_zero hF
      (isSymplecticSelfOrthogonal_iff_forall.mp hSO x hx y hy)]
    exact ⟨fun _ ↦ ihy, fun _ ↦ ihx⟩
  | neg _ _ ihx => rwa [hammingNorm_neg]

private def zmodTwoSign (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

private lemma zmodTwoSign_add (a b : ZMod 2) :
    zmodTwoSign (a + b) = zmodTwoSign a * zmodTwoSign b := by fin_cases a <;> fin_cases b <;> decide

private lemma neg_one_pow_eq_zmodTwoSign (n : ℕ) : (-1 : ℤ) ^ n = zmodTwoSign (n : ZMod 2) := by
  have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [Nat.cast_mul, h2z, zero_mul, pow_mul]; norm_num [zmodTwoSign]
  · rw [Nat.cast_add, Nat.cast_mul, h2z, zero_mul, zero_add, Nat.cast_one, pow_add, pow_mul]
    norm_num [zmodTwoSign]

/-- **Even-length theorem for quaternary Type II additive codes**: every Type II additive code
over a field of order four has even block length `Even (Fintype.card ι)`. -/
theorem IsTypeII.even_card {F ι : Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq F]
    (hF : Nat.card F = 4) {C : AdditiveCode F ι} (hC : IsTypeII C) : Even (Fintype.card ι) := by
  classical
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hinj : Function.Injective (algebraMap (ZMod 2) F) := RingHom.injective _
  have hF_card : Fintype.card F = 4 := by simpa [Nat.card_eq_fintype_card] using hF
  have hC1 := (isTypeII_iff.mp hC).1; have hC2 := (isTypeII_iff.mp hC).2
  have hC_card : Fintype.card C = 2 ^ Fintype.card ι := by
    simpa [Nat.card_eq_fintype_card] using hC1.natCard_eq hF
  let B : (ι → F) → (ι → F) → ZMod 2 := fun u v ↦ ∑ i, Algebra.trace (ZMod 2) F (u i * v i ^ 2)
  have hB_add_right (u c₁ c₂ : ι → F) : B u (c₁ + c₂) = B u c₁ + B u c₂ := by
    dsimp [B]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [add_sq, h2, zero_mul, zero_mul, add_zero, mul_add, map_add]
  have hB_zero_iff (u v : ι → F) : B u v = 0 ↔ traceInnerProd u v = 0 := by
    rw [← hinj.eq_iff, map_zero, algebraMap_sum_trace_mul_sq_eq_traceInnerProd hF]
  have hsign_even {c : ι → F} (hc : c ∈ C) : (-1 : ℤ) ^ hammingNorm c = 1 := (hC2 c hc).neg_one_pow
  have hsign_shift (u : ι → F) (c : C) :
      (-1 : ℤ) ^ hammingNorm (u + c.val) = (-1 : ℤ) ^ hammingNorm u * zmodTwoSign (B u c.val) := by
    rw [neg_one_pow_eq_zmodTwoSign (hammingNorm (u + c.val)),
      hammingNorm_cast_zmod_two_add hF u c.val, zmodTwoSign_add, zmodTwoSign_add,
      ← neg_one_pow_eq_zmodTwoSign (hammingNorm u),
      ← neg_one_pow_eq_zmodTwoSign (hammingNorm c.val), hsign_even c.property, mul_one]
  have hamb_sum : (∑ u : ι → F, (-1 : ℤ) ^ hammingNorm u) = (-2 : ℤ) ^ Fintype.card ι := by
    have hterm (u : ι → F) :
        (-1 : ℤ) ^ hammingNorm u = ∏ i : ι, if u i = 0 then (1 : ℤ) else -1 := by simp
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : ι) (a : F) ↦ if a = 0 then (1 : ℤ) else -1)]
    have hcoord : (∑ a : F, if a = 0 then (1 : ℤ) else -1) = -2 := by
      have hsplit (a : F) : (if a = 0 then (1 : ℤ) else -1) = -1 + if a = 0 then 2 else 0 := by
        by_cases ha : a = 0 <;> simp [ha]
      simp_rw [hsplit]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hF_card,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
    rw [Finset.prod_const, Finset.card_univ, hcoord]
  have hchar_sum (u : ι → F) :
      (∑ c : C, zmodTwoSign (B u c.val)) = if u ∈ C then (Fintype.card C : ℤ) else 0 := by
    by_cases hu : u ∈ C
    · simp only [hu, ↓reduceIte]
      have hu_dual : u ∈ symplecticDual C := by rwa [← isSymplecticSelfDual_iff.mp hC1]
      have hzero : ∀ c : C, zmodTwoSign (B u c.val) = 1 := fun c ↦ by
        simp [zmodTwoSign, (hB_zero_iff u c.val).mpr
            (mem_symplecticDual_iff.mp hu_dual c.val c.property)]
      simp [hzero]
    · simp only [hu, ↓reduceIte]
      have hu_not_dual : u ∉ symplecticDual C := by rwa [← isSymplecticSelfDual_iff.mp hC1]
      rw [mem_symplecticDual_iff] at hu_not_dual; push Not at hu_not_dual
      obtain ⟨c₀, hc₀C, hc₀_ne⟩ := hu_not_dual
      have hBc₀ : B u c₀ = 1 := by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (B u c₀) with h0 | h1
        · exact absurd h0 (mt (hB_zero_iff u c₀).mp hc₀_ne)
        · exact h1
      let S : ℤ := ∑ c : C, zmodTwoSign (B u c.val)
      have hneg : S = -S := by
        calc
          S = ∑ c : C, zmodTwoSign (B u (c + ⟨c₀, hc₀C⟩).val) :=
            (Equiv.sum_comp (Equiv.addRight (⟨c₀, hc₀C⟩ : C))
              (fun c : C ↦ zmodTwoSign (B u c.val))).symm
          _ = ∑ c : C, zmodTwoSign (B u c.val) * (-1) := Finset.sum_congr rfl fun c _ ↦ by
              change zmodTwoSign (B u (c.val + c₀)) = zmodTwoSign (B u c.val) * (-1)
              rw [hB_add_right, zmodTwoSign_add, hBc₀]; rfl
          _ = -S := by rw [← Finset.sum_mul]; ring
      omega
  have hdouble_lhs : (∑ c : C, ∑ u : ι → F, (-1 : ℤ) ^ hammingNorm (u + c.val)) =
      (Fintype.card C : ℤ) * (-2 : ℤ) ^ Fintype.card ι := by
    have hshift_u (c : C) :
        (∑ u : ι → F, (-1 : ℤ) ^ hammingNorm (u + c.val)) = (-2 : ℤ) ^ Fintype.card ι := by
      rw [← hamb_sum]; exact Equiv.sum_comp (Equiv.addRight c.val) (fun u ↦
          (-1 : ℤ) ^ hammingNorm u)
    simp [hshift_u]
  have hdouble_rhs : (∑ c : C, ∑ u : ι → F, (-1 : ℤ) ^ hammingNorm (u + c.val)) =
      (Fintype.card C : ℤ) * (Fintype.card C : ℤ) := by
    rw [Finset.sum_comm]
    calc
      (∑ u : ι → F, ∑ c : C, (-1 : ℤ) ^ hammingNorm (u + c.val))
          = ∑ u : ι → F, (-1 : ℤ) ^ hammingNorm u * ∑ c : C, zmodTwoSign (B u c.val) :=
            Finset.sum_congr rfl fun u _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ hsign_shift u c
      _ = ∑ u : ι → F, if u ∈ C then (Fintype.card C : ℤ) else 0 :=
            Finset.sum_congr rfl fun u _ ↦ by
              rw [hchar_sum u]; split_ifs with hu; exacts [by rw [hsign_even hu, one_mul],
                mul_zero _]
      _ = (Fintype.card C : ℤ) * (Fintype.card C : ℤ) := by
            rw [← Finset.sum_filter]
            have hcf : (Finset.univ.filter fun u : ι → F ↦ u ∈ C).card = Fintype.card C :=
              (Fintype.card_of_subtype (Finset.univ.filter fun u : ι → F ↦ u ∈ C) (by simp)).symm
            simp [hcf]
  have heq_pow : (-2 : ℤ) ^ Fintype.card ι = (2 : ℤ) ^ Fintype.card ι := by
    have hc_ne : (Fintype.card C : ℤ) ≠ 0 := by positivity
    rw [mul_left_cancel₀ hc_ne (hdouble_lhs.symm.trans hdouble_rhs), hC_card, Nat.cast_pow,
      Nat.cast_ofNat]
  by_contra hodd; rw [(Nat.not_even_iff_odd.mp hodd).neg_pow] at heq_pow
  have hpos : (0 : ℤ) < (2 : ℤ) ^ Fintype.card ι := by positivity
  omega
end ParityAndEvenLength

/-! ### Concrete `[Nontrivial]` witnesses over `GaloisField 2 2` -/

section Witnesses
private noncomputable def gf4Omega : GaloisField 2 2 :=
  Classical.choose (exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four
    (GaloisField.card 2 2 (by decide)))

private lemma gf4Omega_spec : gf4Omega ^ 2 + gf4Omega + 1 = 0 :=
  Classical.choose_spec (exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four
    (GaloisField.card 2 2 (by decide)))

private lemma natCard_gf4 : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)

private lemma natCard_range_of_injective {α β : Type*} [AddGroup α] [AddGroup β]
    (f : α →+ β) (hf : Function.Injective f) : Nat.card f.range = Nat.card α :=
  (Nat.card_congr (Equiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩)).symm

private lemma traceInnerProd_algebraMap_zmod_two {F ι : Type*} [CommSemiring F]
    [Algebra (ZMod 2) F] [Fintype ι] (x y : ι → ZMod 2) :
    traceInnerProd (fun i ↦ algebraMap (ZMod 2) F (x i))
      (fun i ↦ algebraMap (ZMod 2) F (y i)) = 0 := by
  rw [traceInnerProd_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hz : x i * y i ^ 2 + x i ^ 2 * y i = 0 := by
    generalize x i = a; generalize y i = b; fin_cases a <;> fin_cases b <;> decide
  simpa only [map_add, map_mul, map_pow, map_zero] using congrArg (algebraMap (ZMod 2) F) hz

private noncomputable def k2EncodeHom : ZMod 2 × ZMod 2 →+ (Fin 2 → GaloisField 2 2) where
  toFun p := ![algebraMap (ZMod 2) (GaloisField 2 2) p.1 +
      algebraMap (ZMod 2) (GaloisField 2 2) p.2 * gf4Omega,
    algebraMap (ZMod 2) (GaloisField 2 2) p.2 +
      algebraMap (ZMod 2) (GaloisField 2 2) p.1 * gf4Omega]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> (dsimp; rw [map_add, map_add]; ring)

/-- **Concrete strictly additive Type II code on `Fin 2` over `GaloisField 2 2`**: the $K_2$ graph
code $\{(0, 0),\, (\omega, 1),\, (1, \omega),\, (\omega^2, \omega^2)\}$. -/
noncomputable def quaternaryK2Code : AdditiveCode (GaloisField 2 2) (Fin 2) := k2EncodeHom.range

/-- **Positive `[Nontrivial]` witness for `IsTypeII`**: `quaternaryK2Code` is Type II. -/
theorem isTypeII_quaternaryK2Code :
    @IsTypeII _ _ _ _ _ (Classical.decEq _) quaternaryK2Code := by
  classical
  have hω01 := (sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four natCard_gf4).mp gf4Omega_spec
  have h1ω_ne : (1 : GaloisField 2 2) + gf4Omega ≠ 0 := fun h ↦
    hω01.2 (CharTwo.add_eq_zero.mp h).symm
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hinj : Function.Injective k2EncodeHom := by
    rw [injective_iff_map_eq_zero]; rintro ⟨a, b⟩ hab
    have h0 : k2EncodeHom (a, b) 0 = 0 := congrFun hab 0
    have h1 : k2EncodeHom (a, b) 1 = 0 := congrFun hab 1
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
    · rfl
    · dsimp [k2EncodeHom] at h0; rw [map_zero, map_one, zero_add, one_mul] at h0
      exact absurd h0 hω01.1
    · dsimp [k2EncodeHom] at h1; rw [map_zero, map_one, zero_add, one_mul] at h1
      exact absurd h1 hω01.1
    · dsimp [k2EncodeHom] at h0; rw [map_one, one_mul] at h0; exact absurd h0 h1ω_ne
  have hcard : Nat.card quaternaryK2Code = 2 ^ Fintype.card (Fin 2) := by
    rw [quaternaryK2Code, natCard_range_of_injective k2EncodeHom hinj]; simp
  have hpair_gen : traceInnerProd (k2EncodeHom (1, 0)) (k2EncodeHom (0, 1)) = 0 := by
    rw [traceInnerProd_def, Fin.sum_univ_two]; dsimp [k2EncodeHom]
    simp only [map_zero, map_one, zero_mul, one_mul, mul_one, one_pow, add_zero, zero_add]
    rw [add_comm gf4Omega (gf4Omega ^ 2)]; exact CharTwo.add_self_eq_zero _
  have hdecomp (a b : ZMod 2) : k2EncodeHom (a, b) =
      (if a = 0 then 0 else k2EncodeHom (1, 0)) + (if b = 0 then 0 else k2EncodeHom (0, 1)) := by
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
    · simp [Prod.mk_zero_zero]
    · simp
    · simp
    · rw [show ((1, 1) : ZMod 2 × ZMod 2) = (1, 0) + (0, 1) by decide, map_add]; simp
  have hSO : IsSymplecticSelfOrthogonal quaternaryK2Code := by
    rw [isSymplecticSelfOrthogonal_iff_forall]; intro u hu v hv
    rw [quaternaryK2Code, AddMonoidHom.mem_range] at hu hv
    rcases hu with ⟨⟨a₁, b₁⟩, rfl⟩; rcases hv with ⟨⟨a₂, b₂⟩, rfl⟩
    rw [hdecomp a₁ b₁, hdecomp a₂ b₂, traceInnerProd_add_left, traceInnerProd_add_right,
      traceInnerProd_add_right]
    rcases hcases a₁ with rfl | rfl <;> rcases hcases b₁ with rfl | rfl <;>
      rcases hcases a₂ with rfl | rfl <;> rcases hcases b₂ with rfl | rfl <;>
      simp [hpair_gen, traceInnerProd_comm (k2EncodeHom (0, 1)) (k2EncodeHom (1, 0))]
  refine ⟨isSymplecticSelfDual_of_isSymplecticSelfOrthogonal_of_natCard_eq natCard_gf4 hSO hcard,
    fun c hc ↦ ?_⟩
  rw [quaternaryK2Code, AddMonoidHom.mem_range] at hc; rcases hc with ⟨⟨a, b⟩, rfl⟩
  have hwt (u : Fin 2 → GaloisField 2 2) :
      hammingNorm u = (if u 0 = 0 then 0 else 1) + (if u 1 = 0 then 0 else 1) := by
    rw [hammingNorm, Finset.card_filter, Fin.sum_univ_two]
    by_cases h0 : u 0 = 0 <;> by_cases h1 : u 1 = 0 <;> simp [h0, h1]
  rw [hwt]; rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
  · simp [k2EncodeHom]
  · dsimp [k2EncodeHom]; simp only [map_zero, map_one, zero_add, one_mul, zero_mul, add_zero,
      hω01.1, one_ne_zero, ↓reduceIte]; decide
  · dsimp [k2EncodeHom]; simp only [map_zero, map_one, zero_add, one_mul, zero_mul, add_zero,
      hω01.1, one_ne_zero, ↓reduceIte]; decide
  · dsimp [k2EncodeHom]; simp only [map_one, one_mul, h1ω_ne, ↓reduceIte]; decide

/-- `quaternaryK2Code` is genuinely additive and **not** an $\mathbb{F}_4$-linear subspace. -/
theorem not_exists_submodule_quaternaryK2Code :
    ¬ ∃ L : Submodule (GaloisField 2 2) (Fin 2 → GaloisField 2 2),
        L.toAddSubgroup = quaternaryK2Code := by
  rintro ⟨L, hL⟩; have hω := gf4Omega_spec
  have hω01 := (sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four natCard_gf4).mp hω
  have hmem : k2EncodeHom (0, 1) ∈ L := by
    change k2EncodeHom (0, 1) ∈ L.toAddSubgroup; rw [hL, quaternaryK2Code]
    exact AddMonoidHom.mem_range.mpr ⟨(0, 1), rfl⟩
  have hsmul : gf4Omega • k2EncodeHom (0, 1) ∈ quaternaryK2Code := hL ▸ L.smul_mem gf4Omega hmem
  rw [quaternaryK2Code, AddMonoidHom.mem_range] at hsmul; rcases hsmul with ⟨⟨a, b⟩, hab⟩
  have h0 : k2EncodeHom (a, b) 0 = (gf4Omega • k2EncodeHom (0, 1)) 0 := congrFun hab 0
  have h1 : k2EncodeHom (a, b) 1 = (gf4Omega • k2EncodeHom (0, 1)) 1 := congrFun hab 1
  have h2 : (2 : GaloisField 2 2) = 0 := CharTwo.two_eq_zero
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
    (dsimp [k2EncodeHom] at h0 h1;
      simp only [map_zero, map_one, zero_mul, one_mul, mul_one, add_zero, zero_add] at h0 h1)
  · exact hω01.1 h1.symm
  · exact hω01.2 h1.symm
  · exact hω01.1 (by linear_combination hω + h0 - h2)
  · exact one_ne_zero (by linear_combination h1)

private noncomputable def gf4PrimeHom (ι : Type*) : (ι → ZMod 2) →+ (ι → GaloisField 2 2) :=
  AddMonoidHom.mk' (fun x i ↦ algebraMap (ZMod 2) (GaloisField 2 2) (x i))
    (fun x y ↦ by ext i; simp [map_add])

private lemma isTypeI_gf4PrimeHom_range {ι : Type*} [Fintype ι] [Nonempty ι] :
    @IsTypeI _ _ _ _ _ (Classical.decEq _) (gf4PrimeHom ι).range := by
  classical
  have hinj_alg : Function.Injective (algebraMap (ZMod 2) (GaloisField 2 2)) := RingHom.injective _
  have hinj : Function.Injective (gf4PrimeHom ι) :=
    fun x y h ↦ funext fun i ↦ hinj_alg (congrFun h i)
  have hcard : Nat.card (gf4PrimeHom ι).range = 2 ^ Fintype.card ι := by
    rw [natCard_range_of_injective (gf4PrimeHom ι) hinj, Nat.card_fun]; simp
  have hSO : IsSymplecticSelfOrthogonal (gf4PrimeHom ι).range := by
    rw [isSymplecticSelfOrthogonal_iff_forall]; intro u hu v hv
    rcases AddMonoidHom.mem_range.mp hu with ⟨x, rfl⟩
    rcases AddMonoidHom.mem_range.mp hv with ⟨y, rfl⟩
    exact traceInnerProd_algebraMap_zmod_two x y
  rw [isTypeI_iff_exists_odd]; obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨isSymplecticSelfDual_of_isSymplecticSelfOrthogonal_of_natCard_eq natCard_gf4 hSO hcard,
    gf4PrimeHom ι (Pi.single i₀ 1), AddMonoidHom.mem_range.mpr ⟨Pi.single i₀ 1, rfl⟩, ?_⟩
  have hfilter : (Finset.univ.filter fun i : ι ↦ gf4PrimeHom ι (Pi.single i₀ 1) i ≠ 0) = {i₀} := by
    ext i; by_cases hi : i = i₀ <;> simp [gf4PrimeHom, hi]
  rw [hammingNorm, hfilter, Finset.card_singleton]; exact odd_one

/-- **Concrete Type I code on `Fin 1` over `GaloisField 2 2`**: $\{0, 1\} \le \mathbb{F}_4^1$. -/
noncomputable def quaternaryTypeIFinOne : AdditiveCode (GaloisField 2 2) (Fin 1) :=
  (gf4PrimeHom (Fin 1)).range

/-- **Positive `[Nontrivial]` witness for `IsTypeI` at odd length**. -/
theorem isTypeI_quaternaryTypeIFinOne :
    @IsTypeI _ _ _ _ _ (Classical.decEq _) quaternaryTypeIFinOne := isTypeI_gf4PrimeHom_range

/-- **Concrete Type I code on `Fin 2` over `GaloisField 2 2`**: $\{0, 1\}^2 \le \mathbb{F}_4^2$. -/
noncomputable def quaternaryTypeIFinTwo : AdditiveCode (GaloisField 2 2) (Fin 2) :=
  (gf4PrimeHom (Fin 2)).range

/-- **Positive `[Nontrivial]` witness for `IsTypeI` at even length**. -/
theorem isTypeI_quaternaryTypeIFinTwo :
    @IsTypeI _ _ _ _ _ (Classical.decEq _) quaternaryTypeIFinTwo := isTypeI_gf4PrimeHom_range

private noncomputable def gf4DiagHom : ZMod 2 →+ (Fin 2 → GaloisField 2 2) :=
  AddMonoidHom.mk' (fun a _ ↦ algebraMap (ZMod 2) (GaloisField 2 2) a)
    (fun a b ↦ by ext; simp [map_add])

/-- **Concrete proper symplectic self-orthogonal non-self-dual code**: $\{(0, 0),\, (1, 1)\} \le
\mathbb{F}_4^2$. -/
noncomputable def quaternaryProperSelfOrthCode : AdditiveCode (GaloisField 2 2) (Fin 2) :=
  gf4DiagHom.range

/-- `quaternaryProperSelfOrthCode` is symplectic self-orthogonal. -/
theorem isSymplecticSelfOrthogonal_quaternaryProperSelfOrthCode :
    IsSymplecticSelfOrthogonal quaternaryProperSelfOrthCode := by
  rw [isSymplecticSelfOrthogonal_iff_forall]; intro u hu v hv
  rw [quaternaryProperSelfOrthCode, AddMonoidHom.mem_range] at hu hv
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  exact traceInnerProd_algebraMap_zmod_two (fun _ ↦ a) (fun _ ↦ b)

/-- **Negative `[Nontrivial]` witness for `IsSymplecticSelfDual`**: `quaternaryProperSelfOrthCode`
is not symplectic self-dual. -/
theorem not_isSymplecticSelfDual_quaternaryProperSelfOrthCode :
    ¬ IsSymplecticSelfDual quaternaryProperSelfOrthCode := by
  intro hSD
  have hinj_alg : Function.Injective (algebraMap (ZMod 2) (GaloisField 2 2)) := RingHom.injective _
  have hinj : Function.Injective gf4DiagHom := fun a b h ↦ hinj_alg (congrFun h 0)
  have hcard4 : Nat.card quaternaryProperSelfOrthCode = 4 := by
    simpa using hSD.natCard_eq natCard_gf4
  have hcard2 : Nat.card quaternaryProperSelfOrthCode = 2 := by
    rw [quaternaryProperSelfOrthCode, natCard_range_of_injective gf4DiagHom hinj]; simp
  omega
end Witnesses
end TauCeti.AdditiveCode
