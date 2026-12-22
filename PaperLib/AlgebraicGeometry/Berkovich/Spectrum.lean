module

public import PaperLib.AlgebraicGeometry.Berkovich.Seminorm
public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Basic

/-!
# Berkovich Spectra, Zariski Support Sections, and Valuation Spectrum Bridges

This module develops the topological, order-theoretic, and spectral structure of Berkovich
multiplicative seminorms (`BerkovichSeminorm R`) and bounded Berkovich spectra
(`BerkovichSpectrum A`), bridging directly to `PrimeSpectrum` and `TauCeti.ValuationSpectrum`:

1. **Pointwise order, Gel'fand topology, closed embedding, and functoriality**: the pointwise
   domination `PartialOrder` on `BerkovichSeminorm R`, order-reversal on supports and closed unit
   balls, the Berkovich pointwise-evaluation topology induced from `R → ℝ`, closedness of
   `{f : R → ℝ | IsBerkovichSeminorm f}`, `Topology.IsClosedEmbedding` into `R → ℝ`, Hausdorff
   separation (`T2Space`), and continuous contravariant functoriality (`comap_mono`,
   `continuous_comap`, `comapHomeomorph`).
2. **Zariski prime support, trivial-seminorm section, and `TauCeti.ValuationSpectrum` bridge**:
   the continuous projection `BerkovichSeminorm.toPrimeSpectrum : BerkovichSeminorm R →
   PrimeSpectrum R` (reversing specialization under `≤`), its canonical right inverse
   `BerkovichSeminorm.ofPrimeSpectrum`, and the rank-one valuation bridge
   `BerkovichSeminorm.toValuation : Valuation R ℝ≥0` and
   `BerkovichSeminorm.toValuationSpectrum : BerkovichSeminorm R → TauCeti.ValuationSpectrum R`
   commuting with `supp`, `suppFun`, `comap`, and `TauCeti.ValuationSpectrum.trivialSection`.
3. **Bounded Berkovich spectrum `BerkovichSpectrum A` (Berkovich 1990, Theorem 1.2.1)**: the
   boundedness predicate `BerkovichSeminorm.IsBounded` (`v a ≤ ‖a‖`) with concrete positive and
   negative witnesses on `ℤ` and `ℚ`, the bundled `BerkovichSpectrum A` over any
   `SeminormedRing A`, its closed embedding into `BerkovichSeminorm A` and `A → ℝ`, Hausdorff
   compactness (`T2Space`, `CompactSpace`) via Tychonoff's theorem on `∏ a, [0, ‖a‖]`,
   contractive functoriality (`BerkovichSpectrum.comap`, `BerkovichSpectrum.comapHomeomorph`), and
   nonemptiness over ultrametric normed division rings (`BerkovichSpectrum.ofNorm`).

## Main declarations

- `MulRingSeminorm.IsUltrametric`, `MulRingSeminorm.comp`,
  `MulRingSeminorm.le_norm_of_le_mul_norm`, `MulRingSeminorm.isUltrametric_iff_natCast_le_one`:
  ultrametricity, pullback, power-multiplicative contraction, and binomial criterion on
  `MulRingSeminorm`.
- `BerkovichSeminorm.instPartialOrder`, `BerkovichSeminorm.instTopologicalSpace`,
  `BerkovichSeminorm.instT2Space`, `isClosed_setOf_isBerkovichSeminorm`,
  `BerkovichSeminorm.isClosedEmbedding_coe`: pointwise partial order, Gel'fand topology,
  Hausdorff separation, and closed embedding into `R → ℝ`.
- `BerkovichSeminorm.comapHomeomorph`: contravariant homeomorphism induced by a ring isomorphism.
- `BerkovichSeminorm.toPrimeSpectrum`, `BerkovichSeminorm.continuous_toPrimeSpectrum`,
  `BerkovichSeminorm.ofPrimeSpectrum`, `BerkovichSeminorm.surjective_toPrimeSpectrum`: continuous
  Zariski support map and its canonical trivial-seminorm section.
- `BerkovichSeminorm.toValuation`, `BerkovichSeminorm.toValuationSpectrum`,
  `BerkovichSeminorm.suppFun_toValuationSpectrum`, `BerkovichSeminorm.toValuationSpectrum_comap`,
  `BerkovichSeminorm.toValuationSpectrum_ofPrimeSpectrum`: bridge from `BerkovichSeminorm R` to
  `TauCeti.ValuationSpectrum R`.
- `BerkovichSeminorm.IsBounded`, `BerkovichSpectrum`, `BerkovichSpectrum.instCompactSpace`,
  `BerkovichSpectrum.instT2Space`, `BerkovichSpectrum.comap`, `BerkovichSpectrum.boundedComap`,
  `BerkovichSpectrum.comapHomeomorph`, `BerkovichSpectrum.ofNorm`: bounded Berkovich spectrum of a
  seminormed ring, compactness, contractive and bounded functoriality, and canonical norm point
  over ultrametric normed division rings.
-/

public section

open scoped NNReal Topology

namespace MulRingSeminorm

section NonAssocRing

variable {R S T : Type*} [NonAssocRing R] [NonAssocRing S] [NonAssocRing T]

/-- A multiplicative ring seminorm `p : MulRingSeminorm R` is ultrametric (or nonarchimedean) if it
satisfies the strong triangle inequality `p (x + y) ≤ max (p x) (p y)` for all `x, y : R`. -/
@[expose] def IsUltrametric (p : MulRingSeminorm R) : Prop :=
  ∀ x y : R, p (x + y) ≤ max (p x) (p y)

/-- Definitional expansion of `MulRingSeminorm.IsUltrametric`. -/
theorem isUltrametric_def (p : MulRingSeminorm R) :
    p.IsUltrametric = ∀ x y : R, p (x + y) ≤ max (p x) (p y) := rfl

/-- A multiplicative ring seminorm `p` is ultrametric if and only if
`p (x + y) ≤ max (p x) (p y)` for all `x, y : R`. -/
@[grind =]
theorem isUltrametric_iff {p : MulRingSeminorm R} :
    p.IsUltrametric ↔ ∀ x y : R, p (x + y) ≤ max (p x) (p y) := Iff.rfl

/-- `MulRingSeminorm.IsUltrametric` coincides with `IsNonarchimedean` on the underlying function. -/
theorem isUltrametric_iff_isNonarchimedean {p : MulRingSeminorm R} :
    p.IsUltrametric ↔ IsNonarchimedean p := Iff.rfl

/-- An ultrametric multiplicative ring seminorm satisfies `p (x - y) ≤ max (p x) (p y)`. -/
theorem IsUltrametric.map_sub_le_max {p : MulRingSeminorm R} (hp : p.IsUltrametric) (x y : R) :
    p (x - y) ≤ max (p x) (p y) := by
  simpa only [sub_eq_add_neg, map_neg_eq_map] using hp x (-y)

/-- Under an ultrametric multiplicative ring seminorm `p`, any finite sum whose terms are bounded
above by `B ≥ 0` is itself bounded above by `B`. -/
theorem IsUltrametric.finset_sum_le {p : MulRingSeminorm R} (hp : p.IsUltrametric)
    {ι : Type*} (s : Finset ι) (f : ι → R) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, p (f i) ≤ B) :
    p (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, map_zero] using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hp (f a) (∑ i ∈ s, f i)).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Under an ultrametric multiplicative ring seminorm `p`, the value of a nonempty finite sum is
bounded by the supremum of the values of its summands. -/
theorem IsUltrametric.finset_sum_le_sup' {p : MulRingSeminorm R} (hp : p.IsUltrametric)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → R) :
    p (∑ i ∈ s, f i) ≤ s.sup' hs (fun i ↦ p (f i)) :=
  (isUltrametric_iff_isNonarchimedean.mp hp).apply_sum_le_sup hs

/-- Every ultrametric multiplicative ring seminorm sends natural-number multiples of `1` to
`[0, 1]`. -/
theorem IsUltrametric.natCast_le_one {p : MulRingSeminorm R} (hp : p.IsUltrametric) (n : ℕ) :
    p n ≤ 1 :=
  (isUltrametric_iff_isNonarchimedean.mp hp).apply_natCast_le_one (by simp) (map_one p)

/-- Every ultrametric multiplicative ring seminorm sends integer multiples of `1` to `[0, 1]`. -/
theorem IsUltrametric.intCast_le_one {p : MulRingSeminorm R} (hp : p.IsUltrametric) (z : ℤ) :
    p z ≤ 1 :=
  (isUltrametric_iff_isNonarchimedean.mp hp).apply_intCast_le_one (by simp) (map_one p)
    (map_neg_eq_map p)

/-- Pullback of a multiplicative ring seminorm along a ring homomorphism `φ : R →+* S`. -/
@[expose] def comp (q : MulRingSeminorm S) (φ : R →+* S) : MulRingSeminorm R where
  toFun r := q (φ r)
  map_zero' := by simp
  add_le' x y := by simpa only [map_add] using map_add_le_add q (φ x) (φ y)
  neg' x := by simp
  map_one' := by simp
  map_mul' x y := by simp

/-- Definitional expansion of `MulRingSeminorm.comp` on functions. -/
theorem comp_def (q : MulRingSeminorm S) (φ : R →+* S) :
    (q.comp φ : R → ℝ) = fun r ↦ q (φ r) := rfl

/-- Evaluation of the pullback `q.comp φ` at `r : R` is `q (φ r)`. -/
@[simp, grind =]
theorem comp_apply (q : MulRingSeminorm S) (φ : R →+* S) (r : R) : q.comp φ r = q (φ r) := rfl

/-- Pulling back a multiplicative ring seminorm along the identity ring homomorphism leaves it
unchanged. -/
@[simp, grind =]
theorem comp_id (p : MulRingSeminorm R) : p.comp (RingHom.id R) = p := by ext; rfl

/-- Associativity of `MulRingSeminorm.comp` along composable ring homomorphisms. -/
theorem comp_assoc (r : MulRingSeminorm T) (ψ : S →+* T) (φ : R →+* S) :
    r.comp (ψ.comp φ) = (r.comp ψ).comp φ := by ext; rfl

/-- Ultrametricity is preserved under pullback along any ring homomorphism. -/
theorem IsUltrametric.comp {q : MulRingSeminorm S} (hq : q.IsUltrametric) (φ : R →+* S) :
    (q.comp φ).IsUltrametric := fun x y ↦ by
  simpa only [comp_apply, map_add] using hq (φ x) (φ y)

end NonAssocRing

section SeminormedRing

variable {A : Type*} [SeminormedRing A]

/-- Power-multiplicative contraction: if a multiplicative ring seminorm `p` on a seminormed ring
`A` satisfies `p a ≤ C * ‖a‖` for some constant `C > 0` and all `a : A`, then `p a ≤ ‖a‖` for all
`a : A`. -/
theorem le_norm_of_le_mul_norm (p : MulRingSeminorm A)
    (h : ∃ C > (0 : ℝ), ∀ a : A, p a ≤ C * ‖a‖) (a : A) :
    p a ≤ ‖a‖ := by
  obtain ⟨C, hC_pos, hC⟩ := h
  rcases (norm_nonneg a).eq_or_lt with ha0 | ha_pos
  · exact (hC a).trans_eq (by rw [← ha0, mul_zero])
  · by_contra! hlt
    have hr_gt : 1 < p a / ‖a‖ := (one_lt_div ha_pos).mpr hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hr_gt
    have hbd : (p a / ‖a‖) ^ (n + 1) ≤ C := by
      rw [div_pow, div_le_iff₀ (pow_pos ha_pos (n + 1)), ← map_pow]
      exact (hC (a ^ (n + 1))).trans
        (mul_le_mul_of_nonneg_left (norm_pow_le' a (Nat.succ_pos n)) hC_pos.le)
    exact hn.not_ge ((pow_le_pow_right₀ hr_gt.le (Nat.le_succ n)).trans hbd)

end SeminormedRing

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, a multiplicative ring seminorm bounded by `1` on natural numbers
is ultrametric. -/
theorem isUltrametric_of_natCast_le_one {p : MulRingSeminorm R} (h : ∀ n : ℕ, p n ≤ 1) :
    p.IsUltrametric := by
  intro x y
  set M : ℝ := max (p x) (p y)
  have hpx : p x ≤ M := le_max_left (p x) (p y)
  have hpy : p y ≤ M := le_max_right (p x) (p y)
  have hM : 0 ≤ M := (apply_nonneg p x).trans hpx
  have hpow : ∀ m : ℕ, p (x + y) ^ m ≤ ((m + 1 : ℕ) : ℝ) * M ^ m := fun m ↦ by
    rw [← map_pow, add_pow]
    refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p)
      (Finset.range (m + 1)) _).trans ?_
    refine (Finset.sum_le_card_nsmul (Finset.range (m + 1)) _ (M ^ m) fun k hk ↦ ?_).trans_eq ?_
    · rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      rw [map_mul, map_mul, map_pow, map_pow]
      have hxy : p x ^ k * p y ^ (m - k) ≤ M ^ m := by
        calc
          p x ^ k * p y ^ (m - k) ≤ M ^ k * M ^ (m - k) :=
            mul_le_mul (pow_le_pow_left₀ (apply_nonneg p x) hpx k)
              (pow_le_pow_left₀ (apply_nonneg p y) hpy (m - k))
              (pow_nonneg (apply_nonneg p y) (m - k)) (pow_nonneg hM k)
          _ = M ^ m := by rw [← pow_add, Nat.add_sub_of_le hk]
      have hnn : 0 ≤ p x ^ k * p y ^ (m - k) :=
        mul_nonneg (pow_nonneg (apply_nonneg p x) k) (pow_nonneg (apply_nonneg p y) (m - k))
      exact (mul_le_mul_of_nonneg_left (h (m.choose k)) hnn).trans ((mul_one _).trans_le hxy)
    · simp [Finset.card_range, nsmul_eq_mul]
  rcases hM.eq_or_lt with hM0 | hM_pos
  · simpa only [← hM0, pow_one, mul_zero] using hpow 1
  · by_contra! hlt
    obtain ⟨m, hm⟩ := Real.exists_natCast_add_one_lt_pow_of_one_lt ((one_lt_div hM_pos).mpr hlt)
    have hm_le : (p (x + y) / M) ^ m ≤ (m : ℝ) + 1 := by
      rw [div_pow, div_le_iff₀ (pow_pos hM_pos m)]
      simpa only [Nat.cast_add, Nat.cast_one] using hpow m
    linarith

/-- Binomial ultrametricity criterion: a multiplicative ring seminorm `p` on a commutative ring `R`
is ultrametric if and only if `p n ≤ 1` for every `n : ℕ`. -/
theorem isUltrametric_iff_natCast_le_one {p : MulRingSeminorm R} :
    p.IsUltrametric ↔ ∀ n : ℕ, p n ≤ 1 :=
  ⟨fun hp n ↦ hp.natCast_le_one n, isUltrametric_of_natCast_le_one⟩

end CommRing

end MulRingSeminorm

section OrderAndTopology

variable {R : Type*} [Ring R]

/-- For any ring `R`, the set `{f : R → ℝ | IsBerkovichSeminorm f}` is closed in the product
space `R → ℝ`. -/
theorem isClosed_setOf_isBerkovichSeminorm : IsClosed {f : R → ℝ | IsBerkovichSeminorm f} := by
  have heq : {f : R → ℝ | IsBerkovichSeminorm f} =
      ({f : R → ℝ | f 0 = 0} ∩ {f : R → ℝ | f 1 = 1}) ∩
      ((⋂ x : R, {f : R → ℝ | 0 ≤ f x}) ∩ (⋂ x : R, {f : R → ℝ | f (-x) = f x})) ∩
      ((⋂ (x : R) (y : R), {f : R → ℝ | f (x + y) ≤ max (f x) (f y)}) ∩
        (⋂ (x : R) (y : R), {f : R → ℝ | f (x * y) = f x * f y})) := by
    ext f
    simp [isBerkovichSeminorm_iff, and_assoc]
  rw [heq]
  refine (((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply 1) continuous_const)).inter
    ((isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_iInter fun x ↦ isClosed_eq (continuous_apply (-x)) (continuous_apply x)))).inter
    ((isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le (continuous_apply (x + y))
        ((continuous_apply x).max (continuous_apply y))).inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_apply (x * y))
          ((continuous_apply x).mul (continuous_apply y))))

namespace BerkovichSeminorm

/-- The underlying `MulRingSeminorm` of any `BerkovichSeminorm R` is ultrametric. -/
theorem isUltrametric_toMulRingSeminorm (v : BerkovichSeminorm R) :
    v.toMulRingSeminorm.IsUltrametric :=
  v.map_add_le_max

/-- Pointwise domination partial order `v ≤ w ↔ ∀ x : R, v x ≤ w x` on `BerkovichSeminorm R`. -/
instance instPartialOrder : PartialOrder (BerkovichSeminorm R) where
  le v w := ∀ x : R, v x ≤ w x
  le_refl v _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm v w h₁ h₂ := ext fun x ↦ le_antisymm (h₁ x) (h₂ x)

/-- Pointwise characterization of `v ≤ w` on `BerkovichSeminorm R`. -/
lemma le_def {v w : BerkovichSeminorm R} : v ≤ w ↔ ∀ x : R, v x ≤ w x :=
  Iff.rfl

/-- Pointwise domination reverses support inclusion: `v ≤ w → w.supp ≤ v.supp`. -/
lemma supp_le_supp_of_le {v w : BerkovichSeminorm R} (h : v ≤ w) : w.supp ≤ v.supp := by
  intro x hx
  rw [mem_supp_iff] at hx ⊢
  exact le_antisymm ((h x).trans_eq hx) (v.apply_nonneg x)

/-- Pointwise domination reverses closed unit ball inclusion:
`w ≤ v → v.closedUnitBall ≤ w.closedUnitBall`. -/
lemma closedUnitBall_le_closedUnitBall_of_le {v w : BerkovichSeminorm R} (h : w ≤ v) :
    v.closedUnitBall ≤ w.closedUnitBall :=
  fun x hx ↦ (h x).trans hx

/-- The Berkovich (Gel'fand / pointwise-evaluation) topology on `BerkovichSeminorm R`, induced
by coercion into the product space `R → ℝ`. -/
instance instTopologicalSpace : TopologicalSpace (BerkovichSeminorm R) :=
  TopologicalSpace.induced (DFunLike.coe : BerkovichSeminorm R → R → ℝ) inferInstance

/-- Function coercion `BerkovichSeminorm R → (R → ℝ)` is topologically inducing. -/
lemma isInducing_coe : Topology.IsInducing (DFunLike.coe : BerkovichSeminorm R → R → ℝ) :=
  ⟨rfl⟩

/-- Function coercion `BerkovichSeminorm R → (R → ℝ)` is a topological embedding. -/
lemma isEmbedding_coe : Topology.IsEmbedding (DFunLike.coe : BerkovichSeminorm R → R → ℝ) :=
  ⟨isInducing_coe, DFunLike.coe_injective⟩

/-- The range of function coercion `BerkovichSeminorm R → (R → ℝ)` is precisely
`{f : R → ℝ | IsBerkovichSeminorm f}`. -/
lemma range_coe_eq_setOf_isBerkovichSeminorm :
    Set.range (DFunLike.coe : BerkovichSeminorm R → R → ℝ) =
      {f : R → ℝ | IsBerkovichSeminorm f} := by
  ext f
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun hf ↦ ⟨ofIsBerkovichSeminorm f hf, by ext x; simp⟩⟩
  rintro ⟨v, rfl⟩
  exact v.isBerkovichSeminorm

/-- Function coercion `BerkovichSeminorm R → (R → ℝ)` is a closed topological embedding. -/
lemma isClosedEmbedding_coe :
    Topology.IsClosedEmbedding (DFunLike.coe : BerkovichSeminorm R → R → ℝ) where
  toIsEmbedding := isEmbedding_coe
  isClosed_range := by
    rw [range_coe_eq_setOf_isBerkovichSeminorm]
    exact isClosed_setOf_isBerkovichSeminorm

/-- Function coercion `BerkovichSeminorm R → (R → ℝ)` is continuous. -/
@[continuity, fun_prop]
lemma continuous_coe : Continuous (DFunLike.coe : BerkovichSeminorm R → R → ℝ) :=
  isInducing_coe.continuous

/-- For every `x : R`, the evaluation map `v ↦ v x` on `BerkovichSeminorm R` is continuous. -/
@[continuity, fun_prop]
lemma continuous_eval (x : R) : Continuous (fun v : BerkovichSeminorm R ↦ v x) :=
  (continuous_apply x).comp continuous_coe

/-- `BerkovichSeminorm R` is a Hausdorff topological space. -/
instance instT2Space : T2Space (BerkovichSeminorm R) :=
  isEmbedding_coe.t2Space

end BerkovichSeminorm

end OrderAndTopology

namespace BerkovichSeminorm

section Functoriality

variable {A B C : Type*} [Ring A] [Ring B] [Ring C]

/-- Pullback along a ring homomorphism `φ : A →+* B` is monotone with respect to pointwise
domination. -/
lemma comap_mono (φ : A →+* B) {v w : BerkovichSeminorm B} (h : v ≤ w) :
    v.comap φ ≤ w.comap φ :=
  fun a ↦ h (φ a)

/-- If `φ : A →+* B` is surjective, then `BerkovichSeminorm.comap φ` is injective. -/
lemma comap_injective_of_surjective {φ : A →+* B} (hφ : Function.Surjective φ) :
    Function.Injective (comap φ) := by
  intro v w hvw
  ext b
  obtain ⟨a, rfl⟩ := hφ b
  simpa using congr_arg (fun u : BerkovichSeminorm A ↦ u a) hvw

/-- Contravariant pullback `BerkovichSeminorm.comap φ` is continuous for the Berkovich topology. -/
@[continuity, fun_prop]
lemma continuous_comap (φ : A →+* B) : Continuous (comap φ) :=
  isInducing_coe.continuous_iff.mpr <| continuous_pi fun a ↦ continuous_eval (φ a)

/-- Contravariant homeomorphism `BerkovichSeminorm B ≃ₜ BerkovichSeminorm A` induced by a ring
isomorphism `e : A ≃+* B`. -/
@[expose] def comapHomeomorph (e : A ≃+* B) : BerkovichSeminorm B ≃ₜ BerkovichSeminorm A where
  toEquiv := comapEquiv e
  continuous_toFun := continuous_comap e.toRingHom
  continuous_invFun := continuous_comap e.symm.toRingHom

/-- Applying `BerkovichSeminorm.comapHomeomorph e` agrees with pulling back along
`e.toRingHom`. -/
@[simp]
lemma comapHomeomorph_apply (e : A ≃+* B) (v : BerkovichSeminorm B) :
    comapHomeomorph e v = v.comap e.toRingHom := rfl

/-- Applying `(BerkovichSeminorm.comapHomeomorph e).symm` agrees with pulling back along
`e.symm.toRingHom`. -/
@[simp]
lemma comapHomeomorph_symm_apply (e : A ≃+* B) (v : BerkovichSeminorm A) :
    (comapHomeomorph e).symm v = v.comap e.symm.toRingHom := rfl

/-- `BerkovichSeminorm.comapHomeomorph` sends the identity ring equivalence to the identity
homeomorphism. -/
@[simp]
lemma comapHomeomorph_refl :
    comapHomeomorph (RingEquiv.refl A) = Homeomorph.refl (BerkovichSeminorm A) := by
  ext v a
  rfl

/-- `BerkovichSeminorm.comapHomeomorph` reverses composition of ring equivalences. -/
lemma comapHomeomorph_trans (e₁ : A ≃+* B) (e₂ : B ≃+* C) :
    comapHomeomorph (e₁.trans e₂) = (comapHomeomorph e₂).trans (comapHomeomorph e₁) := by
  ext v a
  rfl

end Functoriality

section PrimeAndValuationSpectrum

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

/-- The canonical Zariski prime support projection sending `v : BerkovichSeminorm R` to
`⟨v.supp, v.isPrime_supp⟩ : PrimeSpectrum R`. -/
@[expose] def toPrimeSpectrum (v : BerkovichSeminorm R) : PrimeSpectrum R :=
  ⟨v.supp, v.isPrime_supp⟩

/-- The underlying prime ideal of `v.toPrimeSpectrum` is the support ideal `v.supp`. -/
@[simp]
lemma toPrimeSpectrum_asIdeal (v : BerkovichSeminorm R) :
    v.toPrimeSpectrum.asIdeal = v.supp := rfl

/-- An element `r : R` belongs to `v.toPrimeSpectrum.asIdeal` if and only if `v r = 0`. -/
@[grind =]
lemma mem_toPrimeSpectrum_asIdeal_iff (v : BerkovichSeminorm R) (r : R) :
    r ∈ v.toPrimeSpectrum.asIdeal ↔ v r = 0 :=
  v.mem_supp_iff

/-- `v.toPrimeSpectrum` belongs to the Zariski zero locus of a set `s ⊆ R` if and only if every
element of `s` vanishes under `v`. -/
lemma toPrimeSpectrum_mem_zeroLocus_iff (v : BerkovichSeminorm R) (s : Set R) :
    v.toPrimeSpectrum ∈ PrimeSpectrum.zeroLocus s ↔ s ⊆ v.supp :=
  PrimeSpectrum.mem_zeroLocus v.toPrimeSpectrum s

/-- `v.toPrimeSpectrum` belongs to the Zariski basic open `D(f)` if and only if `v f ≠ 0`. -/
lemma toPrimeSpectrum_mem_basicOpen_iff (v : BerkovichSeminorm R) (f : R) :
    v.toPrimeSpectrum ∈ PrimeSpectrum.basicOpen f ↔ v f ≠ 0 := by
  rw [PrimeSpectrum.mem_basicOpen, toPrimeSpectrum_asIdeal, mem_supp_iff]

/-- The preimage of `PrimeSpectrum.basicOpen f` under `toPrimeSpectrum` is `{v | v f ≠ 0}`. -/
lemma preimage_toPrimeSpectrum_basicOpen (f : R) :
    toPrimeSpectrum ⁻¹' (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) =
      {v : BerkovichSeminorm R | v f ≠ 0} := by
  ext v
  simp

/-- The prime support projection `toPrimeSpectrum : BerkovichSeminorm R → PrimeSpectrum R` is
continuous from the Berkovich topology to the Zariski topology. -/
@[continuity, fun_prop]
theorem continuous_toPrimeSpectrum : Continuous (toPrimeSpectrum (R := R)) := by
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
  rintro _ ⟨f, rfl⟩
  rw [preimage_toPrimeSpectrum_basicOpen]
  exact isOpen_ne_fun (continuous_eval f) continuous_const

/-- Pointwise domination reverses Zariski specialization: if `v ≤ w`, then `w.toPrimeSpectrum`
specializes to `v.toPrimeSpectrum` (`w.supp ⊆ v.supp`). -/
lemma specializes_toPrimeSpectrum_of_le {v w : BerkovichSeminorm R} (h : v ≤ w) :
    w.toPrimeSpectrum ⤳ v.toPrimeSpectrum :=
  (PrimeSpectrum.le_iff_specializes w.toPrimeSpectrum v.toPrimeSpectrum).mp (supp_le_supp_of_le h)

/-- Naturality of `toPrimeSpectrum` with respect to ring homomorphisms `φ : A →+* B`. -/
@[simp]
lemma toPrimeSpectrum_comap (φ : A →+* B) (v : BerkovichSeminorm B) :
    (v.comap φ).toPrimeSpectrum = PrimeSpectrum.comap φ v.toPrimeSpectrum := by
  ext a
  simp

/-- Canonical trivial-seminorm section `PrimeSpectrum R → BerkovichSeminorm R` obtained by pulling
back `BerkovichSeminorm.trivial (R ⧸ p.asIdeal)` along `Ideal.Quotient.mk p.asIdeal`. -/
@[expose] noncomputable def ofPrimeSpectrum (p : PrimeSpectrum R) : BerkovichSeminorm R :=
  have : IsDomain (R ⧸ p.asIdeal) := (Ideal.Quotient.isDomain_iff_prime p.asIdeal).mpr p.isPrime
  (trivial (R ⧸ p.asIdeal)).comap (Ideal.Quotient.mk p.asIdeal)

/-- Explicit quotient-pullback formula for `BerkovichSeminorm.ofPrimeSpectrum`. -/
lemma ofPrimeSpectrum_def (p : PrimeSpectrum R) :
    have : IsDomain (R ⧸ p.asIdeal) := (Ideal.Quotient.isDomain_iff_prime p.asIdeal).mpr p.isPrime
    ofPrimeSpectrum p = (trivial (R ⧸ p.asIdeal)).comap (Ideal.Quotient.mk p.asIdeal) :=
  rfl

/-- `ofPrimeSpectrum p` evaluates to `0` on elements of `p.asIdeal`. -/
lemma ofPrimeSpectrum_apply_of_mem {p : PrimeSpectrum R} {r : R} (hr : r ∈ p.asIdeal) :
    ofPrimeSpectrum p r = 0 := by
  have : IsDomain (R ⧸ p.asIdeal) := (Ideal.Quotient.isDomain_iff_prime p.asIdeal).mpr p.isPrime
  rw [ofPrimeSpectrum_def, comap_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hr, trivial_zero]

/-- `ofPrimeSpectrum p` evaluates to `1` on elements outside `p.asIdeal`. -/
lemma ofPrimeSpectrum_apply_of_notMem {p : PrimeSpectrum R} {r : R} (hr : r ∉ p.asIdeal) :
    ofPrimeSpectrum p r = 1 := by
  have : IsDomain (R ⧸ p.asIdeal) := (Ideal.Quotient.isDomain_iff_prime p.asIdeal).mpr p.isPrime
  rw [ofPrimeSpectrum_def, comap_apply]
  exact trivial_of_ne_zero fun h0 ↦ hr (Ideal.Quotient.eq_zero_iff_mem.mp h0)

/-- The support ideal of `ofPrimeSpectrum p` is the prime ideal `p.asIdeal`. -/
@[simp]
lemma supp_ofPrimeSpectrum (p : PrimeSpectrum R) : (ofPrimeSpectrum p).supp = p.asIdeal := by
  ext r
  by_cases hr : r ∈ p.asIdeal
  · simp [ofPrimeSpectrum_apply_of_mem hr, hr]
  · simp [ofPrimeSpectrum_apply_of_notMem hr, hr]

/-- `ofPrimeSpectrum` is a right inverse (section) to `toPrimeSpectrum`. -/
@[simp]
lemma toPrimeSpectrum_ofPrimeSpectrum (p : PrimeSpectrum R) :
    (ofPrimeSpectrum p).toPrimeSpectrum = p :=
  PrimeSpectrum.ext (supp_ofPrimeSpectrum p)

/-- The canonical trivial-seminorm section `ofPrimeSpectrum` is injective. -/
theorem injective_ofPrimeSpectrum : Function.Injective (ofPrimeSpectrum (R := R)) :=
  Function.LeftInverse.injective toPrimeSpectrum_ofPrimeSpectrum

/-- The prime support projection `toPrimeSpectrum : BerkovichSeminorm R → PrimeSpectrum R` is
surjective. -/
theorem surjective_toPrimeSpectrum : Function.Surjective (toPrimeSpectrum (R := R)) :=
  Function.RightInverse.surjective toPrimeSpectrum_ofPrimeSpectrum

/-- Naturality of `ofPrimeSpectrum` with respect to ring homomorphisms `φ : A →+* B`. -/
@[simp]
lemma ofPrimeSpectrum_comap (φ : A →+* B) (q : PrimeSpectrum B) :
    ofPrimeSpectrum (PrimeSpectrum.comap φ q) = (ofPrimeSpectrum q).comap φ := by
  ext a
  by_cases ha : φ a ∈ q.asIdeal
  · have ha' : a ∈ (PrimeSpectrum.comap φ q).asIdeal := ha
    rw [ofPrimeSpectrum_apply_of_mem ha', comap_apply, ofPrimeSpectrum_apply_of_mem ha]
  · have ha' : a ∉ (PrimeSpectrum.comap φ q).asIdeal := ha
    rw [ofPrimeSpectrum_apply_of_notMem ha', comap_apply, ofPrimeSpectrum_apply_of_notMem ha]

/-- `ofPrimeSpectrum` reverses ideal inclusion:
`ofPrimeSpectrum p ≤ ofPrimeSpectrum q ↔ q.asIdeal ≤ p.asIdeal`. -/
@[simp]
lemma ofPrimeSpectrum_le_ofPrimeSpectrum_iff (p q : PrimeSpectrum R) :
    ofPrimeSpectrum p ≤ ofPrimeSpectrum q ↔ q.asIdeal ≤ p.asIdeal := by
  refine ⟨fun h ↦ by simpa using supp_le_supp_of_le h, fun h r ↦ ?_⟩
  by_cases hrq : r ∈ q.asIdeal
  · rw [ofPrimeSpectrum_apply_of_mem (h hrq)]
    exact (ofPrimeSpectrum q).apply_nonneg r
  · rw [ofPrimeSpectrum_apply_of_notMem hrq]
    by_cases hrp : r ∈ p.asIdeal
    · rw [ofPrimeSpectrum_apply_of_mem hrp]
      norm_num
    · rw [ofPrimeSpectrum_apply_of_notMem hrp]

/-- Concrete witness on `ℤ`: `trivial ℤ` projects to the generic point `⟨⊥, Ideal.isPrime_bot⟩` of
`PrimeSpectrum ℤ`. -/
@[simp]
lemma toPrimeSpectrum_trivial_int :
    (trivial ℤ).toPrimeSpectrum = ⟨⊥, Ideal.isPrime_bot⟩ :=
  PrimeSpectrum.ext supp_trivial

private lemma isPrime_span_two_int : (Ideal.span {(2 : ℤ)}).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    omega
  · simp only [Ideal.mem_span_singleton] at hxy ⊢
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · exact Or.inl (Int.dvd_of_emod_eq_zero hx)
    · rcases Int.emod_two_eq_zero_or_one y with hy | hy
      · exact Or.inr (Int.dvd_of_emod_eq_zero hy)
      · have h0 : (x * y) % 2 = 0 := Int.emod_eq_zero_of_dvd hxy
        rw [Int.mul_emod, hx, hy] at h0
        norm_num at h0

/-- Concrete non-vacuity witness on `ℤ`: `BerkovichSeminorm ℤ` is nontrivial, witnessed by the
trivial Berkovich seminorms supported at `(0)` and `(2)`. -/
theorem nontrivial_int : Nontrivial (BerkovichSeminorm ℤ) := by
  refine ⟨ofPrimeSpectrum ⟨⊥, Ideal.isPrime_bot⟩,
    ofPrimeSpectrum ⟨Ideal.span {(2 : ℤ)}, isPrime_span_two_int⟩, ?_⟩
  intro h
  have h2 := congr_arg (fun v : BerkovichSeminorm ℤ ↦ v 2) h
  have hnotmem : (2 : ℤ) ∉ (⊥ : Ideal ℤ) := by
    rw [Ideal.mem_bot]
    norm_num
  have hmem : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.subset_span (Set.mem_singleton (2 : ℤ))
  rw [ofPrimeSpectrum_apply_of_notMem hnotmem, ofPrimeSpectrum_apply_of_mem hmem] at h2
  norm_num at h2

/-- A Berkovich multiplicative seminorm `v` on a commutative ring `R` viewed as a rank-one
`ℝ≥0`-valued `Valuation R ℝ≥0`. -/
@[expose] def toValuation (v : BerkovichSeminorm R) : Valuation R ℝ≥0 where
  toMonoidWithZeroHom := v.toNNReal
  map_add_le_max' := v.toNNReal_add_le_max

/-- Evaluating `v.toValuation` at `x` agrees with `v.toNNReal x`. -/
@[simp, grind =]
lemma toValuation_apply (v : BerkovichSeminorm R) (x : R) :
    v.toValuation x = v.toNNReal x := rfl

/-- Coercing `v.toValuation x` to `ℝ` recovers `v x`. -/
@[simp]
lemma coe_toValuation_apply (v : BerkovichSeminorm R) (x : R) :
    (v.toValuation x : ℝ) = v x := rfl

/-- The support of the rank-one valuation `v.toValuation` equals `v.supp`. -/
@[simp]
lemma supp_toValuation (v : BerkovichSeminorm R) :
    v.toValuation.supp = v.supp := by
  ext x
  simp [Valuation.mem_supp_iff, ← NNReal.coe_inj]

/-- Canonical map sending a Berkovich multiplicative seminorm `v : BerkovichSeminorm R` to its
valuative-relation class `v.toValuationSpectrum : TauCeti.ValuationSpectrum R` (`Spv R`). -/
@[expose] noncomputable def toValuationSpectrum (v : BerkovichSeminorm R) :
    TauCeti.ValuationSpectrum R :=
  TauCeti.ValuationSpectrum.ofValuation v.toValuation

/-- Formula expressing `BerkovichSeminorm.toValuationSpectrum` via
`TauCeti.ValuationSpectrum.ofValuation`. -/
lemma toValuationSpectrum_def (v : BerkovichSeminorm R) :
    v.toValuationSpectrum = TauCeti.ValuationSpectrum.ofValuation v.toValuation :=
  rfl

/-- The valuative relation of `v.toValuationSpectrum` compares `x` and `y` via `v x ≤ v y`. -/
@[simp]
lemma vle_toValuationSpectrum_iff (v : BerkovichSeminorm R) (x y : R) :
    v.toValuationSpectrum.toValuativeRel.vle x y ↔ v x ≤ v y := by
  rw [toValuationSpectrum, TauCeti.ValuationSpectrum.vle_ofValuation, ← NNReal.coe_le_coe,
    coe_toValuation_apply, coe_toValuation_apply]

/-- The support ideal of `v.toValuationSpectrum` equals `v.supp`. -/
@[simp]
lemma supp_toValuationSpectrum (v : BerkovichSeminorm R) :
    v.toValuationSpectrum.supp = v.supp := by
  rw [toValuationSpectrum, TauCeti.ValuationSpectrum.supp_ofValuation, supp_toValuation]

/-- The support projection `TauCeti.ValuationSpectrum.suppFun` commutes with
`BerkovichSeminorm.toValuationSpectrum` and `BerkovichSeminorm.toPrimeSpectrum`. -/
@[simp]
lemma suppFun_toValuationSpectrum (v : BerkovichSeminorm R) :
    TauCeti.ValuationSpectrum.suppFun v.toValuationSpectrum = v.toPrimeSpectrum := by
  ext x
  simp

/-- `BerkovichSeminorm.toValuationSpectrum` commutes with contravariant pullback `comap` along any
ring homomorphism `φ : A →+* B`. -/
@[simp]
lemma toValuationSpectrum_comap (φ : A →+* B) (v : BerkovichSeminorm B) :
    TauCeti.ValuationSpectrum.comap φ v.toValuationSpectrum = (v.comap φ).toValuationSpectrum :=
  TauCeti.ValuationSpectrum.ext' fun a₁ a₂ ↦ by simp

/-- Under `toValuationSpectrum`, the trivial Berkovich seminorm `ofPrimeSpectrum p` at a prime `p`
maps to `TauCeti.ValuationSpectrum.trivialSection p`. -/
@[simp]
lemma toValuationSpectrum_ofPrimeSpectrum (p : PrimeSpectrum R) :
    (ofPrimeSpectrum p).toValuationSpectrum = TauCeti.ValuationSpectrum.trivialSection p := by
  refine TauCeti.ValuationSpectrum.ext' fun x y ↦ ?_
  rw [vle_toValuationSpectrum_iff, TauCeti.ValuationSpectrum.trivialSection_vle_iff]
  by_cases hx : x ∈ p.asIdeal <;> by_cases hy : y ∈ p.asIdeal
  · simp [ofPrimeSpectrum_apply_of_mem hx, ofPrimeSpectrum_apply_of_mem hy, hx]
  · simp [ofPrimeSpectrum_apply_of_mem hx, ofPrimeSpectrum_apply_of_notMem hy, hx]
  · simp [ofPrimeSpectrum_apply_of_notMem hx, ofPrimeSpectrum_apply_of_mem hy, hx, hy]
  · simp [ofPrimeSpectrum_apply_of_notMem hx, ofPrimeSpectrum_apply_of_notMem hy, hy]

end PrimeAndValuationSpectrum

section BoundedSeminorm

variable {A : Type*} [SeminormedRing A]

/-- A Berkovich multiplicative seminorm `v` on a seminormed ring `A` is bounded (or contractive)
if `v a ≤ ‖a‖` for all `a : A`. -/
@[expose] def IsBounded (v : BerkovichSeminorm A) : Prop :=
  ∀ a : A, v a ≤ ‖a‖

/-- Unfolding equivalence for `BerkovichSeminorm.IsBounded`. -/
@[grind =]
lemma isBounded_iff {v : BerkovichSeminorm A} :
    v.IsBounded ↔ ∀ a : A, v a ≤ ‖a‖ :=
  Iff.rfl

/-- The subset `{v : BerkovichSeminorm A | v.IsBounded}` is closed in `BerkovichSeminorm A`. -/
theorem isClosed_setOf_isBounded : IsClosed {v : BerkovichSeminorm A | v.IsBounded} := by
  have heq : {v : BerkovichSeminorm A | v.IsBounded} =
      ⋂ a : A, {v : BerkovichSeminorm A | v a ≤ ‖a‖} := by
    ext v
    simp [isBounded_iff]
  rw [heq]
  exact isClosed_iInter fun a ↦ isClosed_le (continuous_eval a) continuous_const

end BoundedSeminorm

section BoundedWitnesses

/-- Concrete positive witness on `ℤ`: with respect to the standard archimedean norm on `ℤ`,
`trivial ℤ` is bounded (`1 ≤ |n|` for every nonzero `n : ℤ`). -/
theorem isBounded_trivial_int : (trivial ℤ).IsBounded := by
  rw [isBounded_iff]
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · rw [trivial_of_ne_zero hn, ← Int.norm_cast_real, Real.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hn

/-- Concrete negative witness on `ℚ`: with respect to the standard archimedean norm on `ℚ`,
`trivial ℚ` is not bounded (`(trivial ℚ) (1 / 2) = 1 > 1 / 2 = ‖(1 / 2 : ℚ)‖`). -/
theorem not_isBounded_trivial_rat : ¬ (trivial ℚ).IsBounded := by
  rw [isBounded_iff]
  push Not
  refine ⟨1 / 2, ?_⟩
  rw [trivial_of_ne_zero (by norm_num), ← Rat.norm_cast_real, Real.norm_eq_abs]
  norm_num

end BoundedWitnesses

end BerkovichSeminorm

/-- The bounded Berkovich spectrum `𝓜(A)` of a seminormed ring `A`, consisting of all Berkovich
multiplicative seminorms `v : BerkovichSeminorm A` bounded above by the ring seminorm
(`∀ a : A, v a ≤ ‖a‖`). -/
structure BerkovichSpectrum (A : Type*) [SeminormedRing A] where
  /-- The underlying Berkovich multiplicative seminorm on `A`. -/
  toBerkovichSeminorm : BerkovichSeminorm A
  /-- Boundedness by the ambient ring seminorm: `v a ≤ ‖a‖` for all `a : A`. -/
  le_norm' : ∀ a : A, toBerkovichSeminorm a ≤ ‖a‖

namespace BerkovichSpectrum

section SeminormedRing

variable {A : Type*} [SeminormedRing A]

/-- Coercion of a point of `BerkovichSpectrum A` to a real-valued function `A → ℝ`. -/
instance instFunLike : FunLike (BerkovichSpectrum A) A ℝ where
  coe v := v.toBerkovichSeminorm
  coe_injective v w h := by
    cases v
    cases w
    congr
    exact DFunLike.coe_injective h

/-- `BerkovichSpectrum A` is a class of multiplicative ring seminorms `A → ℝ`. -/
instance instMulRingSeminormClass : MulRingSeminormClass (BerkovichSpectrum A) A ℝ where
  map_zero v := map_zero v.toBerkovichSeminorm
  map_one v := map_one v.toBerkovichSeminorm
  map_add_le_add v := map_add_le_add v.toBerkovichSeminorm
  map_mul v := map_mul v.toBerkovichSeminorm
  map_neg_eq_map v := map_neg_eq_map v.toBerkovichSeminorm

/-- `BerkovichSpectrum A` satisfies `NonarchimedeanHomClass`. -/
instance instNonarchimedeanHomClass : NonarchimedeanHomClass (BerkovichSpectrum A) A ℝ where
  map_add_le_max v := v.toBerkovichSeminorm.map_add_le_max

/-- Two points of `BerkovichSpectrum A` are equal if they agree on all elements of `A`. -/
@[ext]
lemma ext {v w : BerkovichSpectrum A} (h : ∀ a, v a = w a) : v = w :=
  DFunLike.ext v w h

/-- Evaluating a constructed point `⟨v, hle⟩ : BerkovichSpectrum A` at `a` yields `v a`. -/
@[simp, grind =]
lemma toBerkovichSeminorm_apply (v : BerkovichSeminorm A) (hle : v.IsBounded) (a : A) :
    (⟨v, hle⟩ : BerkovichSpectrum A) a = v a := rfl

/-- Evaluating the underlying `BerkovichSeminorm` of `v : BerkovichSpectrum A` at `a` yields
`v a`. -/
@[simp, grind =]
lemma apply_toBerkovichSeminorm (v : BerkovichSpectrum A) (a : A) :
    v.toBerkovichSeminorm a = v a := rfl

/-- Coercing `v.toBerkovichSeminorm` to a function `A → ℝ` agrees with coercing `v`. -/
@[simp]
lemma coe_toBerkovichSeminorm (v : BerkovichSpectrum A) :
    (v.toBerkovichSeminorm : A → ℝ) = v := rfl

/-- Every `v : BerkovichSpectrum A` is bounded above by the ambient norm: `v a ≤ ‖a‖`. -/
lemma le_norm (v : BerkovichSpectrum A) (a : A) : v a ≤ ‖a‖ :=
  v.le_norm' a

/-- Every `v : BerkovichSpectrum A` takes nonnegative values. -/
lemma apply_nonneg (v : BerkovichSpectrum A) (a : A) : 0 ≤ v a :=
  v.toBerkovichSeminorm.apply_nonneg a

/-- Every `v : BerkovichSpectrum A` satisfies `BerkovichSeminorm.IsBounded`. -/
lemma isBounded_toBerkovichSeminorm (v : BerkovichSpectrum A) :
    v.toBerkovichSeminorm.IsBounded :=
  v.le_norm'

/-- Pointwise domination partial order `v ≤ w ↔ ∀ a : A, v a ≤ w a` on `BerkovichSpectrum A`. -/
instance instPartialOrder : PartialOrder (BerkovichSpectrum A) where
  le v w := ∀ a : A, v a ≤ w a
  le_refl v _ := le_rfl
  le_trans _ _ _ h₁ h₂ a := (h₁ a).trans (h₂ a)
  le_antisymm v w h₁ h₂ := ext fun a ↦ le_antisymm (h₁ a) (h₂ a)

/-- Pointwise characterization of `v ≤ w` on `BerkovichSpectrum A`. -/
lemma le_def {v w : BerkovichSpectrum A} : v ≤ w ↔ ∀ a : A, v a ≤ w a :=
  Iff.rfl

/-- The Berkovich topology on `BerkovichSpectrum A`, induced from `BerkovichSeminorm A`
(equivalently from the product space `A → ℝ`). -/
instance instTopologicalSpace : TopologicalSpace (BerkovichSpectrum A) :=
  TopologicalSpace.induced toBerkovichSeminorm inferInstance

/-- The forgetful inclusion `toBerkovichSeminorm : BerkovichSpectrum A → BerkovichSeminorm A` is a
closed topological embedding with range `{v | v.IsBounded}`. -/
lemma isClosedEmbedding_toBerkovichSeminorm :
    Topology.IsClosedEmbedding (toBerkovichSeminorm (A := A)) where
  eq_induced := rfl
  injective v w h := ext fun a ↦ congr_arg (fun u : BerkovichSeminorm A ↦ u a) h
  isClosed_range := by
    have hrange : Set.range (toBerkovichSeminorm (A := A)) =
        {v : BerkovichSeminorm A | v.IsBounded} := by
      ext v
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.isBounded_toBerkovichSeminorm, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩
    rw [hrange]
    exact BerkovichSeminorm.isClosed_setOf_isBounded

/-- Function coercion `BerkovichSpectrum A → (A → ℝ)` is a closed topological embedding. -/
lemma isClosedEmbedding_coe :
    Topology.IsClosedEmbedding (DFunLike.coe : BerkovichSpectrum A → A → ℝ) :=
  BerkovichSeminorm.isClosedEmbedding_coe.comp isClosedEmbedding_toBerkovichSeminorm

/-- The forgetful map `toBerkovichSeminorm : BerkovichSpectrum A → BerkovichSeminorm A` is
continuous. -/
@[continuity, fun_prop]
lemma continuous_toBerkovichSeminorm :
    Continuous (toBerkovichSeminorm (A := A)) :=
  isClosedEmbedding_toBerkovichSeminorm.continuous

/-- Function coercion `BerkovichSpectrum A → (A → ℝ)` is continuous. -/
@[continuity, fun_prop]
lemma continuous_coe : Continuous (DFunLike.coe : BerkovichSpectrum A → A → ℝ) :=
  isClosedEmbedding_coe.continuous

/-- For every `a : A`, evaluation `v ↦ v a` on `BerkovichSpectrum A` is continuous. -/
@[continuity, fun_prop]
lemma continuous_eval (a : A) : Continuous (fun v : BerkovichSpectrum A ↦ v a) :=
  (continuous_apply a).comp continuous_coe

/-- The bounded Berkovich spectrum `BerkovichSpectrum A` is Hausdorff. -/
instance instT2Space : T2Space (BerkovichSpectrum A) :=
  isClosedEmbedding_coe.isEmbedding.t2Space

/-- **Berkovich's Compactness Theorem** (Berkovich 1990, Theorem 1.2.1): for every seminormed
ring `A`, the bounded Berkovich spectrum `BerkovichSpectrum A` is compact. -/
instance instCompactSpace : CompactSpace (BerkovichSpectrum A) := by
  rw [← isCompact_univ_iff]
  have hK : IsCompact (Set.univ.pi fun a : A ↦ Set.Icc (0 : ℝ) ‖a‖) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : Set.range (DFunLike.coe : BerkovichSpectrum A → A → ℝ) ⊆
      Set.univ.pi fun a : A ↦ Set.Icc (0 : ℝ) ‖a‖ := by
    rintro _ ⟨v, rfl⟩ a -
    exact ⟨v.apply_nonneg a, v.le_norm a⟩
  have hcomp_range : IsCompact (Set.range (DFunLike.coe : BerkovichSpectrum A → A → ℝ)) :=
    hK.of_isClosed_subset isClosedEmbedding_coe.isClosed_range hsub
  simpa using isClosedEmbedding_coe.isCompact_preimage hcomp_range

end SeminormedRing

section ContractiveFunctoriality

variable {A B C : Type*} [SeminormedRing A] [SeminormedRing B] [SeminormedRing C]

/-- Contractive contravariant pullback `BerkovichSpectrum B → BerkovichSpectrum A` along a
norm-nonincreasing ring homomorphism `φ : A →+* B` (`∀ a, ‖φ a‖ ≤ ‖a‖`). -/
@[expose] def comap (φ : A →+* B) (hφ : ∀ a : A, ‖φ a‖ ≤ ‖a‖) (v : BerkovichSpectrum B) :
    BerkovichSpectrum A where
  toBerkovichSeminorm := v.toBerkovichSeminorm.comap φ
  le_norm' a := (v.le_norm (φ a)).trans (hφ a)

/-- Evaluating the contractive pullback `comap φ hφ v` at `a` yields `v (φ a)`. -/
@[simp, grind =]
lemma comap_apply (φ : A →+* B) (hφ : ∀ a : A, ‖φ a‖ ≤ ‖a‖) (v : BerkovichSpectrum B) (a : A) :
    comap φ hφ v a = v (φ a) := rfl

/-- The underlying `BerkovichSeminorm` of `comap φ hφ v` is `v.toBerkovichSeminorm.comap φ`. -/
@[simp]
lemma toBerkovichSeminorm_comap (φ : A →+* B) (hφ : ∀ a : A, ‖φ a‖ ≤ ‖a‖)
    (v : BerkovichSpectrum B) :
    (comap φ hφ v).toBerkovichSeminorm = v.toBerkovichSeminorm.comap φ := rfl

/-- Contractive pullback `BerkovichSpectrum.comap φ hφ` is continuous. -/
@[continuity, fun_prop]
lemma continuous_comap (φ : A →+* B) (hφ : ∀ a : A, ‖φ a‖ ≤ ‖a‖) :
    Continuous (comap φ hφ) :=
  isClosedEmbedding_toBerkovichSeminorm.isInducing.continuous_iff.mpr <|
    (BerkovichSeminorm.continuous_comap φ).comp continuous_toBerkovichSeminorm

/-- Contravariant pullback `C(BerkovichSpectrum B, BerkovichSpectrum A)` along any linearly
norm-bounded ring homomorphism `φ : A →+* B` (`∃ C > 0, ∀ a, ‖φ a‖ ≤ C * ‖a‖`), sharpening
the bound constant to `1` via power multiplicativity. -/
@[expose] def boundedComap (φ : A →+* B) (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C * ‖a‖) :
    C(BerkovichSpectrum B, BerkovichSpectrum A) where
  toFun v :=
    { toBerkovichSeminorm := v.toBerkovichSeminorm.comap φ
      le_norm' := (v.toBerkovichSeminorm.comap φ).toMulRingSeminorm.le_norm_of_le_mul_norm <| by
        obtain ⟨M, hM_pos, hM⟩ := hφ
        exact ⟨M, hM_pos, fun a ↦ (v.le_norm (φ a)).trans (hM a)⟩ }
  continuous_toFun :=
    isClosedEmbedding_toBerkovichSeminorm.isInducing.continuous_iff.mpr <|
      (BerkovichSeminorm.continuous_comap φ).comp continuous_toBerkovichSeminorm

/-- Evaluating `boundedComap φ hφ v` at `a : A` yields `v (φ a)`. -/
@[simp, grind =]
theorem boundedComap_apply (φ : A →+* B) (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C * ‖a‖)
    (v : BerkovichSpectrum B) (a : A) :
    boundedComap φ hφ v a = v (φ a) :=
  rfl

/-- Pullback along the identity homomorphism is the identity continuous map. -/
@[simp, grind =]
theorem boundedComap_id (hφ : ∃ C > (0 : ℝ), ∀ a : A, ‖(RingHom.id A) a‖ ≤ C * ‖a‖) :
    boundedComap (RingHom.id A) hφ = ContinuousMap.id (BerkovichSpectrum A) := by
  ext v a
  rfl

/-- Contravariant composition law `(ψ ∘ φ)^* = φ^* ∘ ψ^*` for `boundedComap`. -/
theorem boundedComap_comp (φ : A →+* B) (ψ : B →+* C)
    (hφ : ∃ C₁ > (0 : ℝ), ∀ a : A, ‖φ a‖ ≤ C₁ * ‖a‖)
    (hψ : ∃ C₂ > (0 : ℝ), ∀ b : B, ‖ψ b‖ ≤ C₂ * ‖b‖)
    (hψφ : ∃ C₀ > (0 : ℝ), ∀ a : A, ‖(ψ.comp φ) a‖ ≤ C₀ * ‖a‖) :
    boundedComap (ψ.comp φ) hψφ = (boundedComap φ hφ).comp (boundedComap ψ hψ) := by
  ext v a
  rfl

/-- For a contractive ring homomorphism `φ : A →+* B` (`∀ a, ‖φ a‖ ≤ ‖a‖`), `boundedComap` agrees
with `BerkovichSpectrum.comap`. -/
@[simp, grind =]
theorem boundedComap_eq_comap (φ : A →+* B) (hφ : ∀ a : A, ‖φ a‖ ≤ ‖a‖)
    (v : BerkovichSpectrum B) :
    boundedComap φ ⟨1, zero_lt_one, fun a ↦ by simpa only [one_mul] using hφ a⟩ v =
      comap φ hφ v :=
  ext fun _ ↦ rfl

/-- Isometric ring equivalences `e : A ≃+* B` (`∀ a, ‖e a‖ = ‖a‖`) induce homeomorphisms
`BerkovichSpectrum B ≃ₜ BerkovichSpectrum A`. -/
@[expose] def comapHomeomorph (e : A ≃+* B) (he : ∀ a : A, ‖e a‖ = ‖a‖) :
    BerkovichSpectrum B ≃ₜ BerkovichSpectrum A where
  toFun := comap e.toRingHom fun a ↦ (he a).le
  invFun := comap e.symm.toRingHom fun b ↦ by
    simpa [e.apply_symm_apply] using (he (e.symm b)).symm.le
  left_inv v := by ext b; simp
  right_inv v := by ext a; simp
  continuous_toFun := continuous_comap e.toRingHom _
  continuous_invFun := continuous_comap e.symm.toRingHom _

/-- Evaluating `BerkovichSpectrum.comapHomeomorph e he v` at `a` yields `v (e a)`. -/
@[simp]
lemma comapHomeomorph_apply (e : A ≃+* B) (he : ∀ a : A, ‖e a‖ = ‖a‖)
    (v : BerkovichSpectrum B) (a : A) :
    comapHomeomorph e he v a = v (e a) := rfl

/-- Evaluating `(BerkovichSpectrum.comapHomeomorph e he).symm v` at `b` yields `v (e.symm b)`. -/
@[simp]
lemma comapHomeomorph_symm_apply (e : A ≃+* B) (he : ∀ a : A, ‖e a‖ = ‖a‖)
    (v : BerkovichSpectrum A) (b : B) :
    (comapHomeomorph e he).symm v b = v (e.symm b) := rfl

/-- `BerkovichSpectrum.comapHomeomorph` sends the identity ring equivalence to the identity
homeomorphism. -/
@[simp]
lemma comapHomeomorph_refl :
    comapHomeomorph (RingEquiv.refl A) (fun _ ↦ rfl) = Homeomorph.refl (BerkovichSpectrum A) := by
  ext v a
  rfl

/-- `BerkovichSpectrum.comapHomeomorph` reverses composition of isometric ring equivalences. -/
lemma comapHomeomorph_trans (e₁ : A ≃+* B) (he₁ : ∀ a : A, ‖e₁ a‖ = ‖a‖) (e₂ : B ≃+* C)
    (he₂ : ∀ b : B, ‖e₂ b‖ = ‖b‖) :
    comapHomeomorph (e₁.trans e₂) (fun a ↦ (he₂ (e₁ a)).trans (he₁ a)) =
      (comapHomeomorph e₂ he₂).trans (comapHomeomorph e₁ he₁) := by
  ext v a
  rfl

end ContractiveFunctoriality

section UltrametricDivisionRing

variable {K : Type*} [NormedDivisionRing K] [IsUltrametricDist K]

/-- On an ultrametric normed division ring `K`, the ambient norm itself defines a canonical point
of `BerkovichSpectrum K`. -/
@[expose] def ofNorm : BerkovichSpectrum K where
  toBerkovichSeminorm :=
    BerkovichSeminorm.ofIsBerkovichSeminorm norm
      ⟨norm_zero, norm_one, norm_nonneg, norm_neg, IsUltrametricDist.norm_add_le_max, norm_mul⟩
  le_norm' _ := le_rfl

/-- Evaluating `BerkovichSpectrum.ofNorm` at `x` yields `‖x‖`. -/
@[simp, grind =]
lemma ofNorm_apply (x : K) : (ofNorm : BerkovichSpectrum K) x = ‖x‖ := rfl

/-- The bounded Berkovich spectrum of an ultrametric normed division ring is nonempty. -/
instance instNonemptyOfNormedDivisionRing : Nonempty (BerkovichSpectrum K) :=
  ⟨ofNorm⟩

end UltrametricDivisionRing

section Witnesses

/-- Concrete non-vacuity witness on `ℤ`: `BerkovichSpectrum ℤ` is nontrivial, witnessed by the
bounded trivial Berkovich seminorms supported at `(0)` and `(2)`. -/
theorem nontrivial_int : Nontrivial (BerkovichSpectrum ℤ) := by
  have hbound : ∀ p : PrimeSpectrum ℤ, (BerkovichSeminorm.ofPrimeSpectrum p).IsBounded := by
    intro p n
    by_cases hn : n = 0
    · simp [hn]
    · have hle1 : BerkovichSeminorm.ofPrimeSpectrum p n ≤ 1 := by
        by_cases hmem : n ∈ p.asIdeal
        · rw [BerkovichSeminorm.ofPrimeSpectrum_apply_of_mem hmem]
          norm_num
        · rw [BerkovichSeminorm.ofPrimeSpectrum_apply_of_notMem hmem]
      have h1le : (1 : ℝ) ≤ ‖n‖ := by
        rw [← Int.norm_cast_real, Real.norm_eq_abs]
        exact_mod_cast Int.one_le_abs hn
      exact hle1.trans h1le
  let p₀ : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  let p₂ : PrimeSpectrum ℤ := ⟨Ideal.span {(2 : ℤ)}, BerkovichSeminorm.isPrime_span_two_int⟩
  refine ⟨⟨BerkovichSeminorm.ofPrimeSpectrum p₀, hbound p₀⟩,
    ⟨BerkovichSeminorm.ofPrimeSpectrum p₂, hbound p₂⟩, ?_⟩
  intro h
  have h2 := congr_arg (fun v : BerkovichSpectrum ℤ ↦ v 2) h
  have hnotmem : (2 : ℤ) ∉ p₀.asIdeal := by
    change (2 : ℤ) ∉ (⊥ : Ideal ℤ)
    rw [Ideal.mem_bot]
    norm_num
  have hmem : (2 : ℤ) ∈ p₂.asIdeal := Ideal.subset_span (Set.mem_singleton (2 : ℤ))
  change BerkovichSeminorm.ofPrimeSpectrum p₀ 2 = BerkovichSeminorm.ofPrimeSpectrum p₂ 2 at h2
  rw [BerkovichSeminorm.ofPrimeSpectrum_apply_of_notMem hnotmem,
    BerkovichSeminorm.ofPrimeSpectrum_apply_of_mem hmem] at h2
  norm_num at h2

end Witnesses

end BerkovichSpectrum
