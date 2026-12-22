module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.BorelDwork
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.FiniteFieldModel

/-!
# Exact `2k`-th Moments, Finite Euler-Product Integrality, and Moment Zeta Series

This module develops the `2k`-th moment zeta infrastructure for Deligne's hyper-Kloosterman bound:

1. **Moment hypersurface `X2kPt` / `X2k` and exact integer `2k`-th moments**
   (`Dwork.X2kPt`, `Dwork.X2k`, `Dwork.X2kSum`, `Dwork.hyperKloostermanMoment`,
   `Dwork.sum_hyperKloostermanSum_pow_eq_moment`, `Dwork.hyperKloostermanMoment_nonneg`,
   `Dwork.norm_hyperKloostermanSum_pow_le_moment`, `Dwork.hyperKloostermanMoment_le`).
2. **Finite `(ZMod p)ˣ`-grouped Frobenius orbit Euler products**
   (`Dwork.exists_euler_approx_moment`): for every `N : ℕ`, constructs an explicit integer power
   series `G ∈ ℤ[[X]]` with `constantCoeff G = 1` matching the logarithmic derivative of the
   moment zeta series through degree `N`.
3. **Moment zeta series and integer coefficients**
   (`Dwork.momentZetaSeries`, `Dwork.X_mul_derivative_momentZetaSeries`, `Dwork.momentZetaCoeff`,
   `Dwork.coeff_momentZetaSeries_eq_intCast`, `Dwork.momentZetaCoeff_zero`,
   `Dwork.abs_momentZetaCoeff_le`, `Dwork.moment_div_le_momentZetaCoeff`).
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators

/-! ### Moment Hypersurface and Exact Integer `2k`-th Moments -/

section Moments

/-- Points `(a, u, v)` of the `2k`-th moment hypersurface over a commutative ring `K`:
`u_r, v_r ∈ (Kˣ)^n` with `∏_i u_{r,i} = ∏_i v_{r,i} = a` for all `r : Fin k`. -/
@[ext]
structure X2kPt (K : Type*) [CommRing K] (n k : ℕ) where
  /-- Common product parameter `a ∈ Kˣ`. -/
  a : Kˣ
  /-- First `k`-tuple of `n`-tuples of units. -/
  u : Fin k → Fin n → Kˣ
  /-- Second `k`-tuple of `n`-tuples of units. -/
  v : Fin k → Fin n → Kˣ
  hu : ∀ r : Fin k, ∏ i : Fin n, u r i = a
  hv : ∀ r : Fin k, ∏ i : Fin n, v r i = a

/-- Points of the `2k`-th moment hypersurface over `FqSubfield p d m`. -/
abbrev X2k (p d n k m : ℕ) [Fact p.Prime] :=
  X2kPt (FqSubfield p d m) n k

/-- Sum of coordinates `∑_{r, i} (u_{r,i} - v_{r,i})` on `X2kPt K n k`. -/
def X2kSum {K : Type*} [CommRing K] {n k : ℕ} (x : X2kPt K n k) : K :=
  ∑ r : Fin k, ∑ i : Fin n, ((x.u r i : K) - (x.v r i : K))

@[simp]
lemma X2kSum_def {K : Type*} [CommRing K] {n k : ℕ} (x : X2kPt K n k) :
    X2kSum x = ∑ r : Fin k, ∑ i : Fin n, ((x.u r i : K) - (x.v r i : K)) :=
  rfl

private def X2kPt.map {K L : Type*} [CommRing K] [CommRing L] {n k : ℕ}
    (φ : K →+* L) (x : X2kPt K n k) : X2kPt L n k where
  a := Units.map φ.toMonoidHom x.a
  u r i := Units.map φ.toMonoidHom (x.u r i)
  v r i := Units.map φ.toMonoidHom (x.v r i)
  hu r := by rw [← map_prod, x.hu r]
  hv r := by rw [← map_prod, x.hv r]

private lemma X2kPt.map_injective {K L : Type*} [CommRing K] [CommRing L] {n k : ℕ}
    {φ : K →+* L} (hφ : Function.Injective φ) :
    Function.Injective (X2kPt.map (n := n) (k := k) φ) := by
  intro x y h
  ext1
  · exact Units.ext (hφ (congr_arg (fun t => (t.a : L)) h))
  · ext r i; exact hφ (congr_arg (fun t => (t.u r i : L)) h)
  · ext r i; exact hφ (congr_arg (fun t => (t.v r i : L)) h)

private lemma X2kSum_map {K L : Type*} [CommRing K] [CommRing L] {n k : ℕ}
    (φ : K →+* L) (x : X2kPt K n k) :
    X2kSum (x.map φ) = φ (X2kSum x) := by
  simp [X2kSum, X2kPt.map, map_sum, map_sub]

private def X2kPt.scale {K : Type*} [CommRing K] {n k : ℕ} (c : Kˣ)
    (x : X2kPt K n k) : X2kPt K n k where
  a := c ^ n * x.a
  u r i := c * x.u r i
  v r i := c * x.v r i
  hu r := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, x.hu r]
  hv r := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, x.hv r]

private lemma X2kPt.scale_mul {K : Type*} [CommRing K] {n k : ℕ} (c₁ c₂ : Kˣ)
    (x : X2kPt K n k) : (x.scale c₂).scale c₁ = x.scale (c₁ * c₂) := by
  ext1
  · simp [X2kPt.scale, mul_pow, mul_assoc]
  · ext r i; simp [X2kPt.scale, mul_assoc]
  · ext r i; simp [X2kPt.scale, mul_assoc]

private lemma X2kPt.scale_one {K : Type*} [CommRing K] {n k : ℕ} (x : X2kPt K n k) :
    x.scale 1 = x := by
  ext1
  · simp [X2kPt.scale]
  · ext r i; simp [X2kPt.scale]
  · ext r i; simp [X2kPt.scale]

private lemma X2kPt.map_scale {K L : Type*} [CommRing K] [CommRing L] {n k : ℕ}
    (φ : K →+* L) (c : Kˣ) (x : X2kPt K n k) :
    (x.scale c).map φ = (x.map φ).scale (Units.map φ.toMonoidHom c) := by
  ext1
  · simp [X2kPt.map, X2kPt.scale, map_mul, map_pow]
  · ext r i; simp [X2kPt.map, X2kPt.scale, map_mul]
  · ext r i; simp [X2kPt.map, X2kPt.scale, map_mul]

private lemma X2kSum_scale {K : Type*} [CommRing K] {n k : ℕ} (c : Kˣ) (x : X2kPt K n k) :
    X2kSum (x.scale c) = (c : K) * X2kSum x := by
  simp [X2kSum, X2kPt.scale, Finset.mul_sum, mul_sub]

private def x2kEmbed {K : Type*} [CommRing K] (n k : ℕ) :
    X2kPt K n k → Kˣ × (Fin k → Fin n → Kˣ) × (Fin k → Fin n → Kˣ) :=
  fun x => (x.a, x.u, x.v)

private lemma x2kEmbed_injective {K : Type*} [CommRing K] (n k : ℕ) :
    Function.Injective (x2kEmbed (K := K) n k) := by
  intro x y h
  ext1
  · exact congr_arg Prod.fst h
  · exact congr_arg (fun t => t.2.1) h
  · exact congr_arg (fun t => t.2.2) h

instance instFiniteX2kPt {K : Type*} [CommRing K] [Finite Kˣ] (n k : ℕ) :
    Finite (X2kPt K n k) :=
  Finite.of_injective (fun x : X2kPt K n k => (x.a, x.u, x.v)) fun x y h => by
    ext1
    · exact congr_arg Prod.fst h
    · exact congr_arg (fun t => t.2.1) h
    · exact congr_arg (fun t => t.2.2) h

noncomputable instance instFintypeX2k (p d n k m : ℕ) [Fact p.Prime] :
    Fintype (X2k p d n k m) :=
  Fintype.ofFinite _

/-- Exact integer `2k`-th moment `M_{2k}(m)` of hyper-Kloosterman sums over `FqSubfield p d m`. -/
def hyperKloostermanMoment (p d n k m : ℕ) [Fact p.Prime] : ℤ := by
  classical
  exact if m = 0 then 0
    else
      ((Finset.univ.filter fun x : X2k p d n k m =>
          fqTrace p d m (X2kSum x) = 0).card : ℤ) -
      ((Finset.univ.filter fun x : X2k p d n k m =>
          fqTrace p d m (X2kSum x) = 1).card : ℤ)

@[simp]
lemma hyperKloostermanMoment_zero (p d n k : ℕ) [Fact p.Prime] :
    hyperKloostermanMoment p d n k 0 = 0 := by
  simp [hyperKloostermanMoment]

private lemma sum_zmod_units_pow_eq_neg_one {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    {ω : F} (hω : ω ^ p = 1) (hω1 : ω ≠ 1) :
    (∑ t ∈ Finset.univ.erase (0 : ZMod p), ω ^ t.val) = -1 := by
  have hall : (∑ t : ZMod p, ω ^ t.val) = 0 := by
    have heq : (∑ t : ZMod p, ω ^ t.val) = ∑ j ∈ Finset.range p, ω ^ j :=
      Finset.sum_bij (fun t _ => t.val) (fun t _ => Finset.mem_range.mpr t.val_lt)
        (fun _ _ _ _ h => ZMod.val_injective p h)
        (fun j hj => ⟨(j : ZMod p), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
        (fun _ _ => rfl)
    rw [heq]
    have hmul := geom_sum_mul ω p
    rw [hω, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω1)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), ZMod.val_zero, pow_zero] at hall
  exact eq_neg_of_add_eq_zero_right hall

private lemma sum_X2k_canonicalAddChar_eq_moment {p d n k m : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] {ω : F} (hω : ω ^ p = 1) (hω1 : ω ≠ 1) (hm : 1 ≤ m) :
    (∑ x : X2k p d n k m, canonicalAddChar p d m ω hω (X2kSum x)) =
      (hyperKloostermanMoment p d n k m : F) := by
  classical
  have hgroup : (∑ x : X2k p d n k m, canonicalAddChar p d m ω hω (X2kSum x)) =
      ∑ t : ZMod p,
        ((Finset.univ.filter fun x : X2k p d n k m => fqTrace p d m (X2kSum x) = t).card : F) *
          ω ^ t.val := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun x : X2k p d n k m => fqTrace p d m (X2kSum x)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hconst : (∑ x ∈ Finset.univ.filter fun x : X2k p d n k m => fqTrace p d m (X2kSum x) = t,
        canonicalAddChar p d m ω hω (X2kSum x)) =
        ∑ _x ∈ Finset.univ.filter fun x : X2k p d n k m => fqTrace p d m (X2kSum x) = t,
          ω ^ t.val :=
      Finset.sum_congr rfl fun x hx => by
        rw [canonicalAddChar_apply, (Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hgroup, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
    ZMod.val_zero, pow_zero, mul_one]
  have hfiber : ∀ t : ZMod p, t ≠ 0 →
      (Finset.univ.filter fun x : X2k p d n k m => fqTrace p d m (X2kSum x) = t).card =
      (Finset.univ.filter fun x : X2k p d n k m => fqTrace p d m (X2kSum x) = 1).card := by
    intro t ht
    let tu : (ZMod p)ˣ := Units.mk0 t ht
    let cu : (FqSubfield p d m)ˣ := zmodUnitInFq p d m tu
    have hcu_val : (cu : FqSubfield p d m) = zmodInFq p d m t :=
      Subtype.ext (zmodUnitInFq_coe p d m tu)
    have hcu_inv : ((cu⁻¹ : (FqSubfield p d m)ˣ) : FqSubfield p d m) = zmodInFq p d m t⁻¹ := by
      have h1 : (cu : FqSubfield p d m) *
          ((cu⁻¹ : (FqSubfield p d m)ˣ) : FqSubfield p d m) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 : (cu : FqSubfield p d m) * zmodInFq p d m t⁻¹ = 1 := by
        apply Subtype.ext
        rw [Subfield.coe_mul, zmodUnitInFq_coe, zmodInFq_coe, Subfield.coe_one, ← map_mul]
        change algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (t * t⁻¹) = 1
        rw [mul_inv_cancel₀ ht, map_one]
      exact mul_left_cancel₀ cu.ne_zero (h1.trans h2.symm)
    refine Finset.card_bij (fun x _ => x.scale cu⁻¹) (fun x hx => ?_)
      (fun x₁ _ x₂ _ h => by
        have h' := congr_arg (X2kPt.scale cu) h
        simpa [X2kPt.scale_mul, X2kPt.scale_one] using h')
      (fun y hy => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [X2kSum_scale, hcu_inv, fqTrace_mul_zmod, hx, inv_mul_cancel₀ ht]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y.scale cu, ?_, by rw [X2kPt.scale_mul, inv_mul_cancel, X2kPt.scale_one]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [X2kSum_scale, hcu_val, fqTrace_mul_zmod, hy, mul_one]
  have hsum_nz :
      (∑ t ∈ Finset.univ.erase (0 : ZMod p),
        ((Finset.univ.filter fun x : X2k p d n k m => fqTrace p d m (X2kSum x) = t).card : F) *
          ω ^ t.val) =
      ((Finset.univ.filter fun x : X2k p d n k m => fqTrace p d m (X2kSum x) = 1).card : F) *
        ∑ t ∈ Finset.univ.erase (0 : ZMod p), ω ^ t.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [hfiber t (Finset.mem_erase.mp ht).1]
  rw [hsum_nz, sum_zmod_units_pow_eq_neg_one hω hω1, mul_neg_one, ← sub_eq_add_neg]
  simp only [hyperKloostermanMoment, Nat.ne_of_gt hm, ↓reduceIte, Int.cast_sub, Int.cast_natCast]

/-- In any field `F` with a `p`-th root `ω ≠ 1`, the `2k`-th moment of hyper-Kloosterman sums
over `FqSubfield p d m` equals `(hyperKloostermanMoment p d n k m : F)`. -/
theorem sum_hyperKloostermanSum_pow_eq_moment {p d n k m : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] {ω : F} (hω : ω ^ p = 1) (hω1 : ω ≠ 1) (hm : 1 ≤ m) :
    ∑ a : (FqSubfield p d m)ˣ,
      (AddChar.hyperKloostermanSum (canonicalAddChar p d m ω hω) n a) ^ k *
      (AddChar.hyperKloostermanSum (canonicalAddChar p d m ω⁻¹ (by simp [hω])) n a) ^ k =
    (hyperKloostermanMoment p d n k m : F) := by
  classical
  let K := FqSubfield p d m
  let ψ : AddChar K F := canonicalAddChar p d m ω hω
  let ψi : AddChar K F := canonicalAddChar p d m ω⁻¹ (by simp [hω])
  have hψi : ∀ x : K, ψi x = ψ (-x) := fun x => by
    have hinv : ψi = ψ⁻¹ := canonicalAddChar_inv p d m ω hω
    rw [hinv, AddChar.inv_apply, ψ.map_neg_eq_inv]
  have ha_expand : ∀ a : Kˣ,
      (AddChar.hyperKloostermanSum ψ n a) ^ k * (AddChar.hyperKloostermanSum ψi n a) ^ k =
      ∑ puv ∈ (Fintype.piFinset fun _ : Fin k => Units.hyperbolaFinset n a) ×ˢ
          (Fintype.piFinset fun _ : Fin k => Units.hyperbolaFinset n a),
        ψ (∑ r : Fin k, ∑ i : Fin n, ((puv.1 r i : K) - (puv.2 r i : K))) := by
    intro a
    have hpow : ∀ S : F, S ^ k = ∏ _r : Fin k, S := fun S => by simp
    rw [AddChar.hyperKloostermanSum_def, AddChar.hyperKloostermanSum_def, hpow, hpow,
      Finset.prod_univ_sum, Finset.prod_univ_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun puv _ => ?_
    have hψ_sum : ∀ (s : Finset (Fin k)) (g : Fin k → K),
        ψ (∑ r ∈ s, g r) = ∏ r ∈ s, ψ (g r) := fun s g =>
      Finset.induction_on s (by simp) fun r s hr ih => by
        rw [Finset.sum_insert hr, Finset.prod_insert hr, ψ.map_add_eq_mul, ih]
    rw [← Finset.prod_mul_distrib, hψ_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [hψi, ← ψ.map_add_eq_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ => (sub_eq_add_neg _ _).symm
  rw [Finset.sum_congr rfl fun a _ => ha_expand a]
  rw [← sum_X2k_canonicalAddChar_eq_moment hω hω1 hm]
  trans ∑ s ∈ (Finset.univ : Finset Kˣ).sigma (fun a =>
      (Fintype.piFinset fun _ : Fin k => Units.hyperbolaFinset n a) ×ˢ
        (Fintype.piFinset fun _ : Fin k => Units.hyperbolaFinset n a)),
      ψ (∑ r : Fin k, ∑ i : Fin n, ((s.2.1 r i : K) - (s.2.2 r i : K)))
  · symm; exact Finset.sum_sigma _ _ _
  refine Finset.sum_bij
    (fun s hs => ⟨s.1, s.2.1, s.2.2,
      fun r => Units.mem_hyperbolaFinset.mp
        ((Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hs).2).1) r),
      fun r => Units.mem_hyperbolaFinset.mp
        ((Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hs).2).2) r)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun ⟨a₁, u₁, v₁⟩ _ ⟨a₂, u₂, v₂⟩ _ h => by
      have ha : a₁ = a₂ := congr_arg X2kPt.a h
      subst ha
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (congr_arg X2kPt.u h) (congr_arg X2kPt.v h))))
    (fun x _ => ⟨⟨x.a, (x.u, x.v)⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun r => Units.mem_hyperbolaFinset.mpr (x.hu r),
         Fintype.mem_piFinset.mpr fun r => Units.mem_hyperbolaFinset.mpr (x.hv r)⟩⟩, rfl⟩)
    (fun _ _ => rfl)

private lemma moment_real_eq_sum_norm_pow {p d n k m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (hyperKloostermanMoment p d n k m : ℝ) =
      ∑ a : (FqSubfield p d m)ˣ,
        ‖AddChar.hyperKloostermanSum
          (canonicalAddChar p d m (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero)) n
          a‖ ^ (2 * k) := by
  have hp : p.Prime := Fact.out
  have hω := expTwoPiI_pow hp.ne_zero
  have hC := sum_hyperKloostermanSum_pow_eq_moment (p := p) (d := d) (n := n) (k := k) (m := m)
    (F := ℂ) hω (expTwoPiI_ne_one hp.one_lt) hm
  have hterm : ∀ a : (FqSubfield p d m)ˣ,
      (AddChar.hyperKloostermanSum (canonicalAddChar p d m (expTwoPiI p) hω) n a) ^ k *
      (AddChar.hyperKloostermanSum (canonicalAddChar p d m (expTwoPiI p)⁻¹ (by simp [hω])) n a) ^
        k =
      ((‖AddChar.hyperKloostermanSum (canonicalAddChar p d m (expTwoPiI p) hω) n a‖ ^
        (2 * k) : ℝ) : ℂ) := by
    intro a
    rw [canonicalAddChar_inv p d m (expTwoPiI p) hω, ← AddChar.star_hyperKloostermanSum,
      ← mul_pow, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rw [← pow_mul]
  simp_rw [hterm] at hC
  rw [← Complex.ofReal_sum, ← Complex.ofReal_intCast] at hC
  exact (Complex.ofReal_injective hC).symm

/-- Every `2k`-th moment `hyperKloostermanMoment p d n k m` is nonnegative. -/
theorem hyperKloostermanMoment_nonneg (p d n k m : ℕ) [Fact p.Prime] :
    0 ≤ hyperKloostermanMoment p d n k m := by
  cases m with
  | zero => simp
  | succ r =>
    have hR : (0 : ℝ) ≤ (hyperKloostermanMoment p d n k (r + 1) : ℝ) := by
      rw [moment_real_eq_sum_norm_pow (Nat.succ_pos r)]
      exact Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
    exact_mod_cast hR

/-- Pointwise bound: the `2k`-th power of the norm of a canonical hyper-Kloosterman sum is bounded
by the `2k`-th moment. -/
theorem norm_hyperKloostermanSum_pow_le_moment {p d n k m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (a₀ : (FqSubfield p d 1)ˣ) :
    ‖AddChar.hyperKloostermanSum
        (canonicalAddChar p d m (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero)) n
        (Units.map (fqSubfieldIncl p d m).toMonoidHom a₀)‖ ^ (2 * k) ≤
      (hyperKloostermanMoment p d n k m : ℝ) := by
  rw [moment_real_eq_sum_norm_pow hm]
  exact Finset.single_le_sum (f := fun a : (FqSubfield p d m)ˣ =>
      ‖AddChar.hyperKloostermanSum
        (canonicalAddChar p d m (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero)) n
        a‖ ^ (2 * k))
    (fun _ _ => pow_nonneg (norm_nonneg _) _) (Finset.mem_univ _)

/-- Trivial cardinality upper bound on the `2k`-th moment:
`M_{2k}(m) ≤ ((p ^ d) ^ (1 + 2 * k * n)) ^ m`. -/
theorem hyperKloostermanMoment_le {p d n k m : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    hyperKloostermanMoment p d n k m ≤ ((p ^ d : ℤ) ^ (1 + 2 * k * n)) ^ m := by
  classical
  cases m with
  | zero => simp
  | succ r =>
    simp only [hyperKloostermanMoment, Nat.succ_ne_zero, ↓reduceIte]
    have hsub : ((Finset.univ.filter fun x : X2k p d n k (r + 1) =>
        fqTrace p d (r + 1) (X2kSum x) = 0).card : ℤ) -
      ((Finset.univ.filter fun x : X2k p d n k (r + 1) =>
        fqTrace p d (r + 1) (X2kSum x) = 1).card : ℤ) ≤
      (Fintype.card (X2k p d n k (r + 1)) : ℤ) := by
      have hle : (Finset.univ.filter fun x : X2k p d n k (r + 1) =>
          fqTrace p d (r + 1) (X2kSum x) = 0).card ≤ Fintype.card (X2k p d n k (r + 1)) :=
        Finset.card_filter_le _ _
      linarith [Nat.cast_le (α := ℤ).mpr hle,
        Nat.cast_nonneg (α := ℤ) (Finset.univ.filter fun x : X2k p d n k (r + 1) =>
          fqTrace p d (r + 1) (X2kSum x) = 1).card]
    refine hsub.trans ?_
    have hu_le : Fintype.card (FqSubfield p d (r + 1))ˣ ≤ p ^ (d * (r + 1)) := by
      rw [← card_fqSubfield p d (r + 1) hd (Nat.succ_pos r)]
      exact Fintype.card_le_of_injective Units.val Units.val_injective
    have hcard_x2k : Fintype.card (X2k p d n k (r + 1)) ≤
        ((p ^ d) ^ (1 + 2 * k * n)) ^ (r + 1) := by
      calc
        Fintype.card (X2k p d n k (r + 1))
          ≤ Fintype.card ((FqSubfield p d (r + 1))ˣ ×
              (Fin k → Fin n → (FqSubfield p d (r + 1))ˣ) ×
              (Fin k → Fin n → (FqSubfield p d (r + 1))ˣ)) :=
            Fintype.card_le_of_injective _ (x2kEmbed_injective (K := FqSubfield p d (r + 1)) n k)
        _ = Fintype.card (FqSubfield p d (r + 1))ˣ ^ (1 + 2 * k * n) := by
            simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
            rw [← pow_add, ← pow_mul, ← pow_succ']
            congr 1; ring
        _ ≤ (p ^ (d * (r + 1))) ^ (1 + 2 * k * n) := Nat.pow_le_pow_left hu_le _
        _ = ((p ^ d) ^ (1 + 2 * k * n)) ^ (r + 1) := by
            rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    exact_mod_cast hcard_x2k

end Moments

/-! ### Finite `(ZMod p)ˣ`-Grouped Frobenius Orbit Euler Product -/

section EulerApprox

private def frobRingHom (p d : ℕ) [Fact p.Prime] :
    AlgebraicClosure (ZMod p) →+* AlgebraicClosure (ZMod p) :=
  iterateFrobenius (AlgebraicClosure (ZMod p)) p (max 1 d)

private lemma frobX2k_iterate_map (p d n k m : ℕ) [Fact p.Prime]
    (x : X2kPt (AlgebraicClosure (ZMod p)) n k) :
    (((X2kPt.map (frobRingHom p d))^[m] x).a : AlgebraicClosure (ZMod p)) =
      (x.a : AlgebraicClosure (ZMod p)) ^ ((p ^ max 1 d) ^ m) ∧
    (∀ r i, (((X2kPt.map (frobRingHom p d))^[m] x).u r i : AlgebraicClosure (ZMod p)) =
      (x.u r i : AlgebraicClosure (ZMod p)) ^ ((p ^ max 1 d) ^ m)) ∧
    (∀ r i, (((X2kPt.map (frobRingHom p d))^[m] x).v r i : AlgebraicClosure (ZMod p)) =
      (x.v r i : AlgebraicClosure (ZMod p)) ^ ((p ^ max 1 d) ^ m)) := by
  induction m with
  | zero => simp
  | succ t ih =>
    simp only [Function.iterate_succ_apply', pow_succ, pow_mul]
    refine ⟨?_, fun r i => ?_, fun r i => ?_⟩
    · change (((X2kPt.map (frobRingHom p d))^[t] x).a : AlgebraicClosure (ZMod p)) ^
          (p ^ max 1 d) = _
      rw [ih.1]
    · change (((X2kPt.map (frobRingHom p d))^[t] x).u r i : AlgebraicClosure (ZMod p)) ^
          (p ^ max 1 d) = _
      rw [ih.2.1 r i]
    · change (((X2kPt.map (frobRingHom p d))^[t] x).v r i : AlgebraicClosure (ZMod p)) ^
          (p ^ max 1 d) = _
      rw [ih.2.2 r i]

private lemma frobX2k_fix_iff {p d n k m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (x : X2kPt (AlgebraicClosure (ZMod p)) n k) :
    (X2kPt.map (frobRingHom p d))^[m] x = x ↔
      ∃ y : X2k p d n k m, y.map (FqSubfield p d m).subtype = x := by
  have hpow_eq : (p ^ max 1 d) ^ m = p ^ (max 1 d * max 1 m) := by
    rw [← pow_mul, max_eq_right hm]
  constructor
  · intro hfix
    have hiter := frobX2k_iterate_map p d n k m x
    rw [hfix, hpow_eq] at hiter
    let mkU : ∀ u : (AlgebraicClosure (ZMod p))ˣ,
        (u : AlgebraicClosure (ZMod p)) ∈ FqSubfield p d m → (FqSubfield p d m)ˣ :=
      fun u hu => Units.mk0 ⟨u.val, hu⟩ fun h0 => u.ne_zero (congr_arg Subtype.val h0)
    refine ⟨{
      a := mkU x.a ((mem_fqSubfield).mpr hiter.1.symm)
      u := fun r i => mkU (x.u r i) ((mem_fqSubfield).mpr (hiter.2.1 r i).symm)
      v := fun r i => mkU (x.v r i) ((mem_fqSubfield).mpr (hiter.2.2 r i).symm)
      hu := fun r => by
        apply Units.ext; apply Subtype.ext
        simpa [mkU] using congr_arg Units.val (x.hu r)
      hv := fun r => by
        apply Units.ext; apply Subtype.ext
        simpa [mkU] using congr_arg Units.val (x.hv r) }, ?_⟩
    ext1
    · exact Units.ext rfl
    · ext r i; rfl
    · ext r i; rfl
  · rintro ⟨y, rfl⟩
    have hiter := frobX2k_iterate_map p d n k m (y.map (FqSubfield p d m).subtype)
    ext1
    · exact Units.ext (by
        rw [hiter.1, hpow_eq]
        exact mem_fqSubfield.mp (y.a : FqSubfield p d m).property)
    · ext r i
      rw [hiter.2.1 r i, hpow_eq]
      exact mem_fqSubfield.mp (y.u r i : FqSubfield p d m).property
    · ext r i
      rw [hiter.2.2 r i, hpow_eq]
      exact mem_fqSubfield.mp (y.v r i : FqSubfield p d m).property

/-- **Finite Euler-product approximation for moments**: for every `N : ℕ`, there is an explicit
integer power series `G ∈ ℤ[[X]]` with `constantCoeff G = 1` whose logarithmic derivative matches
`∑_{m ≥ 1} M_{2k}(m) X^m` through degree `N`. -/
theorem exists_euler_approx_moment (p d n k : ℕ) [Fact p.Prime] (N : ℕ) :
    ∃ G : PowerSeries ℤ, PowerSeries.constantCoeff G = 1 ∧
      ∀ m ∈ Finset.Icc 1 N,
        PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative G) =
          PowerSeries.coeff m (PowerSeries.mk
            (fun j => if j = 0 then 0 else hyperKloostermanMoment p d n k j) * G) := by
  classical
  let Kbar := AlgebraicClosure (ZMod p)
  let σ : X2kPt Kbar n k → X2kPt Kbar n k := X2kPt.map (frobRingHom p d)
  have hσ_inj : Function.Injective σ := X2kPt.map_injective (frobRingHom p d).injective
  let incl : ∀ m : ℕ, X2k p d n k m → X2kPt Kbar n k :=
    fun m => X2kPt.map (FqSubfield p d m).subtype
  have hincl_inj : ∀ m : ℕ, Function.Injective (incl m) :=
    fun m => X2kPt.map_injective (FqSubfield p d m).subtype.injective
  let zbar : (ZMod p)ˣ → Kbarˣ := Units.map (algebraMap (ZMod p) Kbar).toMonoidHom
  have hzbar_mul : ∀ c₁ c₂ : (ZMod p)ˣ, zbar c₁ * zbar c₂ = zbar (c₁ * c₂) :=
    fun c₁ c₂ => (map_mul (Units.map (algebraMap (ZMod p) Kbar).toMonoidHom) c₁ c₂).symm
  have hzbar_one : zbar 1 = 1 :=
    map_one (Units.map (algebraMap (ZMod p) Kbar).toMonoidHom)
  have hzbar_fix : ∀ c : (ZMod p)ˣ, Units.map (frobRingHom p d).toMonoidHom (zbar c) = zbar c :=
    fun c => Units.ext (by
      change (algebraMap (ZMod p) Kbar (c : ZMod p)) ^ (p ^ max 1 d) = _
      rw [← map_pow]
      have hc : (c : ZMod p) ^ (p ^ max 1 d) = (c : ZMod p) := by
        induction (max 1 d), (le_max_left 1 d) using Nat.le_induction with
        | base => simp
        | succ t _ ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      rw [hc]; rfl)
  have hσ_scale : ∀ (c : (ZMod p)ˣ) (m : ℕ) (x : X2kPt Kbar n k),
      σ^[m] (x.scale (zbar c)) = (σ^[m] x).scale (zbar c) := by
    intro c m x
    induction m with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [σ, X2kPt.map_scale, hzbar_fix]
  let S_N : Finset (X2kPt Kbar n k) :=
    (Finset.Icc 1 N).biUnion fun m => Finset.univ.image (incl m)
  have hmem_SN : ∀ x : X2kPt Kbar n k, x ∈ S_N ↔ ∃ m ∈ Finset.Icc 1 N, σ^[m] x = x := by
    intro x
    simp only [S_N, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, hm, y, rfl⟩
      exact ⟨m, hm, (frobX2k_fix_iff (Finset.mem_Icc.mp hm).1 _).mpr ⟨y, rfl⟩⟩
    · rintro ⟨m, hm, hfix⟩
      obtain ⟨y, hy⟩ := (frobX2k_fix_iff (Finset.mem_Icc.mp hm).1 _).mp hfix
      exact ⟨m, hm, y, hy⟩
  let per : X2kPt Kbar n k → ℕ := fun x =>
    if hx : ∃ m : ℕ, 1 ≤ m ∧ σ^[m] x = x then Nat.find hx else 1
  have hper_pos : ∀ x, 1 ≤ per x := fun x => by
    dsimp [per]; split_ifs with hx
    · exact (Nat.find_spec hx).1
    · exact le_rfl
  have hper_congr : ∀ {x y : X2kPt Kbar n k},
      (∀ m, σ^[m] y = y ↔ σ^[m] x = x) → per y = per x := by
    intro x y hiff
    have hex : (∃ m, 1 ≤ m ∧ σ^[m] y = y) ↔ (∃ m, 1 ≤ m ∧ σ^[m] x = x) := by simp_rw [hiff]
    dsimp [per]
    by_cases hx : ∃ m, 1 ≤ m ∧ σ^[m] x = x
    · have hy := hex.mpr hx
      simp only [hy, hx, ↓reduceDIte]
      exact le_antisymm
        (Nat.find_min' hy ⟨(Nat.find_spec hx).1, (hiff _).mpr (Nat.find_spec hx).2⟩)
        (Nat.find_min' hx ⟨(Nat.find_spec hy).1, (hiff _).mp (Nat.find_spec hy).2⟩)
    · have hy : ¬ ∃ m, 1 ≤ m ∧ σ^[m] y = y := fun h => hx (hex.mp h)
      simp only [hy, hx, ↓reduceDIte]
  have hper_frob : ∀ x, per (σ x) = per x := fun x => hper_congr fun m => by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']; exact hσ_inj.eq_iff
  have hper_scale : ∀ (c : (ZMod p)ˣ) (x : X2kPt Kbar n k), per (x.scale (zbar c)) = per x :=
    fun c x => hper_congr fun m => by
      rw [hσ_scale]
      exact ⟨fun h => by
        simpa [X2kPt.scale_mul, X2kPt.scale_one] using congr_arg (X2kPt.scale (zbar c)⁻¹) h,
        fun h => by rw [h]⟩
  have hper_fix : ∀ x ∈ S_N, σ^[per x] x = x := fun x hx => by
    obtain ⟨m, hm, hfix⟩ := (hmem_SN x).mp hx
    have hex : ∃ m, 1 ≤ m ∧ σ^[m] x = x := ⟨m, (Finset.mem_Icc.mp hm).1, hfix⟩
    have hpeq : per x = Nat.find hex := by simp only [per, hex, ↓reduceDIte]
    rw [hpeq]; exact (Nat.find_spec hex).2
  have hper_dvd : ∀ x ∈ S_N, ∀ m : ℕ, 1 ≤ m → (σ^[m] x = x ↔ per x ∣ m) := by
    intro x hx m hm
    obtain ⟨m₀, hm₀, hfix₀⟩ := (hmem_SN x).mp hx
    have hex : ∃ t, 1 ≤ t ∧ σ^[t] x = x := ⟨m₀, (Finset.mem_Icc.mp hm₀).1, hfix₀⟩
    have hper_eq : per x = Nat.find hex := by simp only [per, hex, ↓reduceDIte]
    have hmul_fix : ∀ q : ℕ, σ^[per x * q] x = x := by
      intro q; induction q with
      | zero => simp
      | succ s ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper_fix x hx, ih]
    constructor
    · intro hfix
      have hrem_fix : σ^[m % per x] x = x := by
        have h1 : σ^[m % per x] (σ^[per x * (m / per x)] x) = x := by
          rw [← Function.iterate_add_apply, add_comm, Nat.div_add_mod]; exact hfix
        rwa [hmul_fix] at h1
      by_contra hndvd
      have hpos : 1 ≤ m % per x :=
        Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      exact Nat.find_min hex (hper_eq ▸ Nat.mod_lt m (hper_pos x)) ⟨hpos, hrem_fix⟩
    · rintro ⟨q, rfl⟩; exact hmul_fix q
  have hSN_frob : ∀ x ∈ S_N, σ x ∈ S_N := fun x hx => by
    obtain ⟨m, hm, hfix⟩ := (hmem_SN x).mp hx
    refine (hmem_SN _).mpr ⟨m, hm, ?_⟩
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfix]
  have hSN_scale : ∀ (c : (ZMod p)ˣ) {x}, x ∈ S_N → x.scale (zbar c) ∈ S_N := fun c x hx => by
    obtain ⟨m, hm, hfix⟩ := (hmem_SN x).mp hx
    exact (hmem_SN _).mpr ⟨m, hm, by rw [hσ_scale, hfix]⟩
  -- Orbits under `σ`.
  let orb : X2kPt Kbar n k → Finset (X2kPt Kbar n k) :=
    fun x => (Finset.range (per x)).image fun j => σ^[j] x
  have horb_card : ∀ x ∈ S_N, (orb x).card = per x := by
    intro x hx
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hlt_absurd : ∀ a b : ℕ, a < b → b < per x → σ^[a] x = σ^[b] x → False := by
      intro a b hab hb heq
      have hdiff : σ^[b - a] x = x := hσ_inj.iterate a (by
        rw [← Function.iterate_add_apply, add_comm, Nat.sub_add_cancel hab.le]; exact heq.symm)
      have hle := Nat.le_of_dvd (by omega) ((hper_dvd x hx (b - a) (by omega)).mp hdiff)
      omega
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hlt_absurd i j hlt hj hij).elim
    · rfl
    · exact (hlt_absurd j i hgt hi hij.symm).elim
  have horb_self : ∀ x, x ∈ orb x := fun x =>
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (hper_pos x), rfl⟩
  have horb_frob_eq : ∀ x ∈ S_N, orb (σ x) = orb x := by
    intro x hx
    ext y
    simp only [orb, hper_frob, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [← Function.iterate_succ_apply]
      by_cases hlt : j + 1 < per x
      · exact ⟨j + 1, hlt, rfl⟩
      · have hjeq : j.succ = per x := by omega
        exact ⟨0, hper_pos x, by rw [hjeq, hper_fix x hx]; rfl⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero =>
        have hpeq : (per x - 1).succ = per x := by have := hper_pos x; omega
        exact ⟨per x - 1, by have := hper_pos x; omega, by
          rw [← Function.iterate_succ_apply, hpeq, hper_fix x hx]; rfl⟩
      | succ t => exact ⟨t, by omega, by rw [← Function.iterate_succ_apply]⟩
  have horb_mem_eq : ∀ x ∈ S_N, ∀ y ∈ orb x, orb y = orb x ∧ y ∈ S_N ∧ per y = per x := by
    intro x hx y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    clear hy hj
    induction j with
    | zero => exact ⟨rfl, hx, rfl⟩
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(horb_frob_eq _ ih.2.1).trans ih.1, hSN_frob _ ih.2.1, (hper_frob _).trans ih.2.2⟩
  -- Base trace `baseTrace x : ZMod p` at the minimal period `per x`.
  let baseTrace : X2kPt Kbar n k → ZMod p := fun x =>
    if hx : x ∈ S_N then
      fqTrace p d (per x) (X2kSum
        ((frobX2k_fix_iff (hper_pos x) x).mp (hper_fix x hx)).choose)
    else 0
  have hbaseTrace_eq : ∀ (x : X2kPt Kbar n k) (hx : x ∈ S_N) (y : X2k p d n k (per x)),
      incl (per x) y = x → baseTrace x = fqTrace p d (per x) (X2kSum y) := by
    intro x hx y hy
    simp only [baseTrace, hx, ↓reduceDIte]
    have hsp := ((frobX2k_fix_iff (hper_pos x) x).mp (hper_fix x hx)).choose_spec
    rw [hincl_inj (per x) (hsp.trans hy.symm)]
  have htr_cast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (y : X2k p d n k m₁),
      incl m₂ (hm ▸ y) = incl m₁ y ∧
      fqTrace p d m₂ (X2kSum (hm ▸ y)) = fqTrace p d m₁ (X2kSum y) := by
    rintro m₁ _ rfl y; exact ⟨rfl, rfl⟩
  have hbaseTrace_frob : ∀ x ∈ S_N, baseTrace (σ x) = baseTrace x := by
    intro x hx
    obtain ⟨y, hy⟩ := (frobX2k_fix_iff (hper_pos x) x).mp (hper_fix x hx)
    obtain ⟨y', hy'⟩ :=
      (frobX2k_fix_iff (hper_pos (σ x)) (σ x)).mp (hper_fix (σ x) (hSN_frob x hx))
    rw [hbaseTrace_eq x hx y hy, hbaseTrace_eq (σ x) (hSN_frob x hx) y' hy']
    have hp_eq : per (σ x) = per x := hper_frob x
    let y₁ : X2k p d n k (per x) := hp_eq ▸ y'
    have ⟨hy₁_incl, htr_eq⟩ := htr_cast hp_eq y'
    have hy₁ : incl (per x) y₁ = σ x := hy₁_incl.trans hy'
    have hsum_frob : ((X2kSum y₁ : FqSubfield p d (per x)) : Kbar) =
        ((X2kSum y : FqSubfield p d (per x)) : Kbar) ^ (p ^ max 1 d) := by
      change (FqSubfield p d (per x)).subtype (X2kSum y₁) =
        frobRingHom p d ((FqSubfield p d (per x)).subtype (X2kSum y))
      rw [← X2kSum_map, ← X2kSum_map]
      change X2kSum (incl (per x) y₁) = frobRingHom p d (X2kSum (incl (per x) y))
      rw [hy₁]; dsimp only [incl]; rw [hy, ← X2kSum_map]
    rw [← htr_eq]
    exact fqTrace_frob_eq (X2kSum y) (X2kSum y₁) hsum_frob
  have hbaseTrace_scale : ∀ (c : (ZMod p)ˣ) {x}, x ∈ S_N →
      baseTrace (x.scale (zbar c)) = (c : ZMod p) * baseTrace x := by
    intro c x hx
    obtain ⟨y, hy⟩ := (frobX2k_fix_iff (hper_pos x) x).mp (hper_fix x hx)
    have hcx := hSN_scale c hx
    have hp_eq : per x = per (x.scale (zbar c)) := (hper_scale c x).symm
    let y_sc : X2k p d n k (per x) := y.scale (zmodUnitInFq p d (per x) c)
    let yc : X2k p d n k (per (x.scale (zbar c))) := hp_eq ▸ y_sc
    have ⟨hyc_incl, htr_eq⟩ := htr_cast hp_eq y_sc
    have hyc : incl (per (x.scale (zbar c))) yc = x.scale (zbar c) := by
      rw [hyc_incl]
      simp only [incl, y_sc, X2kPt.map_scale]
      have hu : Units.map (FqSubfield p d (per x)).subtype.toMonoidHom
          (zmodUnitInFq p d (per x) c) = zbar c := Units.ext (zmodUnitInFq_coe p d (per x) c)
      rw [hu, hy]
    rw [hbaseTrace_eq x hx y hy, hbaseTrace_eq _ hcx yc hyc, htr_eq, X2kSum_scale]
    have hcu : (zmodUnitInFq p d (per x) c : FqSubfield p d (per x)) =
        zmodInFq p d (per x) (c : ZMod p) := Subtype.ext (zmodUnitInFq_coe p d (per x) c)
    rw [hcu]
    exact fqTrace_mul_zmod p d (per x) (c : ZMod p) (X2kSum y)
  have htrace_at_m : ∀ {m : ℕ} (hm : 1 ≤ m) (y : X2k p d n k m) (hx : incl m y ∈ S_N),
      fqTrace p d m (X2kSum y) =
        ((m / per (incl m y) : ℕ) : ZMod p) * baseTrace (incl m y) := by
    intro m hm y hx
    let x := incl m y
    have hdvd : per x ∣ m :=
      (hper_dvd x hx m hm).mp ((frobX2k_fix_iff hm x).mpr ⟨y, rfl⟩)
    obtain ⟨y₀, hy₀⟩ := (frobX2k_fix_iff (hper_pos x) x).mp (hper_fix x hx)
    rw [hbaseTrace_eq x hx y₀ hy₀]
    have hxy : ((X2kSum y₀ : FqSubfield p d (per x)) : Kbar) =
        ((X2kSum y : FqSubfield p d m) : Kbar) := by
      change (FqSubfield p d (per x)).subtype (X2kSum y₀) = (FqSubfield p d m).subtype (X2kSum y)
      rw [← X2kSum_map, ← X2kSum_map]; exact congr_arg X2kSum hy₀
    exact fqTrace_tower (hper_pos x) hm hdvd (X2kSum y₀) (X2kSum y) hxy
  -- Partition `S_N` into `S₀` (`baseTrace = 0`) and `S₁` (`baseTrace = 1`) and form orbits.
  let S₀ : Finset (X2kPt Kbar n k) := S_N.filter fun x => baseTrace x = 0
  let S₁ : Finset (X2kPt Kbar n k) := S_N.filter fun x => baseTrace x = 1
  let orbs₀ := S₀.image orb
  let orbs₁ := S₁.image orb
  have horb_sum : ∀ (A : Finset (X2kPt Kbar n k)) (hA_sub : A ⊆ S_N)
      (hA_inv : ∀ x ∈ A, σ x ∈ A) (f : ℕ → ℤ),
      (∑ 𝒪 ∈ A.image orb, (𝒪.card : ℤ) * f 𝒪.card) = ∑ x ∈ A, f (per x) := by
    intro A hA_sub hA_inv f
    have hdisj : Set.PairwiseDisjoint (A.image orb : Set (Finset (X2kPt Kbar n k))) id := by
      intro 𝒪₁ h₁ 𝒪₂ h₂ hne
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
      rw [Function.onFun, id, id, Finset.disjoint_left]
      intro z hz₁ hz₂
      exact hne ((horb_mem_eq x₁ (hA_sub hx₁) z hz₁).1.symm.trans
        (horb_mem_eq x₂ (hA_sub hx₂) z hz₂).1)
    have hbiU : (A.image orb).biUnion id = A := by
      ext y; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
      refine ⟨?_, fun hy => ⟨orb y, ⟨y, hy, rfl⟩, horb_self y⟩⟩
      rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      clear hy hj
      induction j with
      | zero => exact hx
      | succ t ih => rw [Function.iterate_succ_apply']; exact hA_inv _ ih
    conv_rhs => rw [← hbiU, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun 𝒪 h𝒪 => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h𝒪
    have hconst : (∑ y ∈ orb x, f (per y)) = ∑ _y ∈ orb x, f (orb x).card :=
      Finset.sum_congr rfl fun y hy => by
        rw [(horb_mem_eq x (hA_sub hx) y hy).2.2, horb_card x (hA_sub hx)]
    rw [id, hconst, Finset.sum_const, nsmul_eq_mul]
  have hS_inv : ∀ (t : ZMod p) (x : X2kPt Kbar n k),
      x ∈ S_N.filter (fun z => baseTrace z = t) →
      σ x ∈ S_N.filter (fun z => baseTrace z = t) := fun t x hx => by
    have ⟨hxN, htx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hSN_frob x hxN, (hbaseTrace_frob x hxN).trans htx⟩
  -- Build the Euler product `G₀ * G₁` and compute its logarithmic derivative `L₀ + L₁`.
  let G₀ : PowerSeries ℤ := ∏ 𝒪 ∈ orbs₀, invOneSubXPow 𝒪.card
  let G₁ : PowerSeries ℤ := ∏ 𝒪 ∈ orbs₁, (oneSubXPow 𝒪.card * invOneSubXPow (p * 𝒪.card))
  let L₀ : PowerSeries ℤ :=
    ∑ 𝒪 ∈ orbs₀, PowerSeries.mk fun j => if j ≠ 0 ∧ 𝒪.card ∣ j then (𝒪.card : ℤ) else 0
  let L₁ : PowerSeries ℤ :=
    ∑ 𝒪 ∈ orbs₁,
      ((PowerSeries.mk fun j => if j ≠ 0 ∧ 𝒪.card ∣ j then -(𝒪.card : ℤ) else 0) +
       (PowerSeries.mk fun j => if j ≠ 0 ∧ p * 𝒪.card ∣ j then ((p * 𝒪.card : ℕ) : ℤ) else 0))
  have horb_pos : ∀ 𝒪 ∈ orbs₀ ∪ orbs₁, 1 ≤ 𝒪.card := fun 𝒪 h𝒪 => by
    rcases Finset.mem_union.mp h𝒪 with h | h <;>
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      rw [horb_card x (Finset.mem_filter.mp hx).1]; exact hper_pos x
  have hG₀_deriv : PowerSeries.X * PowerSeries.derivative G₀ = L₀ * G₀ :=
    X_mul_derivative_prod_eq orbs₀ _ _ fun 𝒪 h𝒪 =>
      X_mul_derivative_invOneSubXPow (horb_pos 𝒪 (Finset.mem_union_left _ h𝒪))
  have hG₁_deriv : PowerSeries.X * PowerSeries.derivative G₁ = L₁ * G₁ :=
    X_mul_derivative_prod_eq orbs₁ _ _ fun 𝒪 h𝒪 =>
      X_mul_derivative_mul_eq
        (X_mul_derivative_oneSubXPow (horb_pos 𝒪 (Finset.mem_union_right _ h𝒪)))
        (X_mul_derivative_invOneSubXPow
          (Nat.mul_pos (Fact.out : p.Prime).pos (horb_pos 𝒪 (Finset.mem_union_right _ h𝒪))))
  refine ⟨G₀ * G₁, ?_, ?_⟩
  · have hc0 : PowerSeries.constantCoeff G₀ = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun 𝒪 _ => constantCoeff_invOneSubXPow 𝒪.card
    have hc1 : PowerSeries.constantCoeff G₁ = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun 𝒪 h𝒪 => by
        rw [map_mul, constantCoeff_oneSubXPow (horb_pos 𝒪 (Finset.mem_union_right _ h𝒪)),
          constantCoeff_invOneSubXPow, mul_one]
    rw [map_mul, hc0, hc1, mul_one]
  · intro m hm
    rw [X_mul_derivative_mul_eq hG₀_deriv hG₁_deriv, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    congr 1
    have hq1_le : q.1 ≤ N := by
      have := Finset.mem_antidiagonal.mp hq; have := (Finset.mem_Icc.mp hm).2; omega
    cases hq1 : q.1 with
    | zero => simp [L₀, L₁]
    | succ r =>
      let j := r + 1
      have hj_pos : 1 ≤ j := Nat.succ_pos r
      have hj0 : j ≠ 0 := Nat.succ_ne_zero r
      have hj_mem : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hj_pos, by omega⟩
      simp only [PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
      have hL₀_c : PowerSeries.coeff j L₀ = ∑ x ∈ S₀, if per x ∣ j then (1 : ℤ) else 0 := by
        simp only [L₀, map_sum, PowerSeries.coeff_mk, hj0, ne_eq, not_false_eq_true, true_and]
        rw [← horb_sum S₀ (Finset.filter_subset _ _) (hS_inv 0)
          (fun d => if d ∣ j then (1 : ℤ) else 0)]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      have hL₁_c : PowerSeries.coeff j L₁ =
          ∑ x ∈ S₁, ((if p * per x ∣ j then (p : ℤ) else 0) -
            (if per x ∣ j then (1 : ℤ) else 0)) := by
        simp only [L₁, map_sum, map_add, PowerSeries.coeff_mk, hj0, ne_eq, not_false_eq_true,
          true_and]
        rw [← horb_sum S₁ (Finset.filter_subset _ _) (hS_inv 1)
          (fun d => (if p * d ∣ j then (p : ℤ) else 0) - (if d ∣ j then (1 : ℤ) else 0))]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> push_cast <;> ring
      -- Compare integer values by casting to `ℂ` via `ω = expTwoPiI p`.
      apply Int.cast_injective (α := ℂ)
      let ω := expTwoPiI p
      have hω : ω ^ p = 1 := expTwoPiI_pow (Fact.out : p.Prime).ne_zero
      have hω1 : ω ≠ 1 := expTwoPiI_ne_one (Fact.out : p.Prime).one_lt
      rw [← sum_X2k_canonicalAddChar_eq_moment hω hω1 hj_pos]
      let Wj : Finset (X2kPt Kbar n k) := Finset.univ.image (incl j)
      have hWj_sub : Wj ⊆ S_N := fun x hx => Finset.mem_biUnion.mpr ⟨j, hj_mem, hx⟩
      have hWj_iff : ∀ x ∈ S_N, x ∈ Wj ↔ per x ∣ j := fun x hx => by
        simp only [Wj, Finset.mem_image, Finset.mem_univ, true_and]
        rw [← frobX2k_fix_iff hj_pos, hper_dvd x hx j hj_pos]
      have hsum_Wj : (∑ y : X2k p d n k j, canonicalAddChar p d j ω hω (X2kSum y)) =
          ∑ x ∈ Wj, ω ^ (((j / per x : ℕ) : ZMod p) * baseTrace x).val := by
        refine Finset.sum_bij (fun y _ => incl j y)
          (fun y _ => Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)
          (fun _ _ _ _ h => hincl_inj j h)
          (fun x hx => by
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨y, Finset.mem_univ _, rfl⟩)
          (fun y _ => by
            simp only [canonicalAddChar_apply]
            rw [htrace_at_m hj_pos y
              (hWj_sub (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩))])
      rw [hsum_Wj, ← Finset.sum_filter_add_sum_filter_not Wj (fun x => baseTrace x = 0)]
      have hpart0 : (∑ x ∈ Wj.filter (fun x => baseTrace x = 0),
          ω ^ (((j / per x : ℕ) : ZMod p) * baseTrace x).val) =
          ((∑ x ∈ S₀, if per x ∣ j then (1 : ℤ) else 0 : ℤ) : ℂ) := by
        have hfeq : Wj.filter (fun x => baseTrace x = 0) = S₀.filter (fun x => per x ∣ j) := by
          ext x; simp only [S₀, Finset.mem_filter]
          exact ⟨fun ⟨hxW, h0⟩ => ⟨⟨hWj_sub hxW, h0⟩, (hWj_iff x (hWj_sub hxW)).mp hxW⟩,
            fun ⟨⟨hxN, h0⟩, hdvd⟩ => ⟨(hWj_iff x hxN).mpr hdvd, h0⟩⟩
        have hconst : (∑ x ∈ S₀.filter (fun x => per x ∣ j),
            ω ^ (((j / per x : ℕ) : ZMod p) * baseTrace x).val) =
            ∑ _x ∈ S₀.filter (fun x => per x ∣ j), (1 : ℂ) :=
          Finset.sum_congr rfl fun x hx => by
            have h0 : baseTrace x = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            simp [h0]
        rw [hfeq, hconst]
        simp
      have hpart1 : (∑ x ∈ Wj.filter (fun x => ¬ baseTrace x = 0),
          ω ^ (((j / per x : ℕ) : ZMod p) * baseTrace x).val) =
          ((∑ x ∈ S₁, ((if p * per x ∣ j then (p : ℤ) else 0) -
            (if per x ∣ j then (1 : ℤ) else 0)) : ℤ) : ℂ) := by
        let T1 := S₁.filter (fun x => per x ∣ j)
        have hbij : (∑ x ∈ Wj.filter (fun x => ¬ baseTrace x = 0),
            ω ^ (((j / per x : ℕ) : ZMod p) * baseTrace x).val) =
            ∑ pcy ∈ (Finset.univ : Finset (ZMod p)ˣ) ×ˢ T1,
              ω ^ (((j / per pcy.2 : ℕ) : ZMod p) * (pcy.1 : ZMod p)).val := by
          refine Finset.sum_bij
            (fun x hx =>
              let cu : (ZMod p)ˣ := Units.mk0 (baseTrace x) (Finset.mem_filter.mp hx).2
              (cu, x.scale (zbar cu⁻¹)))
            (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ h => ?_) (fun pcy hpcy => ?_) (fun x hx => ?_)
          · obtain ⟨hxW, hbt0⟩ := Finset.mem_filter.mp hx
            have hxN := hWj_sub hxW
            refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hSN_scale _ hxN, ?_⟩, ?_⟩⟩
            · rw [hbaseTrace_scale _ hxN]; exact inv_mul_cancel₀ hbt0
            · rw [hper_scale]; exact (hWj_iff x hxN).mp hxW
          · have hbt_eq : baseTrace x₁ = baseTrace x₂ :=
              congr_arg (fun t : (ZMod p)ˣ × _ => (t.1 : ZMod p)) h
            have hcu_eq : Units.mk0 (baseTrace x₁) (Finset.mem_filter.mp hx₁).2 =
                Units.mk0 (baseTrace x₂) (Finset.mem_filter.mp hx₂).2 := Units.ext hbt_eq
            have hsc : x₁.scale (zbar (Units.mk0 (baseTrace x₁) (Finset.mem_filter.mp hx₁).2)⁻¹) =
                x₂.scale (zbar (Units.mk0 (baseTrace x₁) (Finset.mem_filter.mp hx₁).2)⁻¹) := by
              have h2 := congr_arg Prod.snd h; rwa [← hcu_eq] at h2
            have h3 := congr_arg (X2kPt.scale (zbar (Units.mk0 (baseTrace x₁)
              (Finset.mem_filter.mp hx₁).2))) hsc
            simpa [X2kPt.scale_mul, hzbar_mul, hzbar_one, X2kPt.scale_one] using h3
          · obtain ⟨_, hy⟩ := Finset.mem_product.mp hpcy
            obtain ⟨hyS1, hdvd⟩ := Finset.mem_filter.mp hy
            obtain ⟨hyN, hbt1⟩ := Finset.mem_filter.mp hyS1
            have hbt : baseTrace (pcy.2.scale (zbar pcy.1)) = (pcy.1 : ZMod p) := by
              rw [hbaseTrace_scale _ hyN, hbt1, mul_one]
            have hmem : pcy.2.scale (zbar pcy.1) ∈ Wj.filter (fun x => ¬ baseTrace x = 0) :=
              Finset.mem_filter.mpr ⟨(hWj_iff _ (hSN_scale pcy.1 hyN)).mpr (by rwa [hper_scale]),
                by rw [hbt]; exact pcy.1.ne_zero⟩
            refine ⟨pcy.2.scale (zbar pcy.1), hmem, ?_⟩
            have hcu : Units.mk0 (baseTrace (pcy.2.scale (zbar pcy.1)))
                (Finset.mem_filter.mp hmem).2 = pcy.1 := Units.ext hbt
            refine Prod.ext hcu ?_
            simp [hcu, X2kPt.scale_mul, hzbar_mul, hzbar_one, X2kPt.scale_one]
          · simp only [hper_scale, Units.val_mk0]
        rw [hbij, Finset.sum_product_right]
        have hinner : ∀ y ∈ T1,
            (∑ c : (ZMod p)ˣ, ω ^ (((j / per y : ℕ) : ZMod p) * (c : ZMod p)).val) =
            (((if p * per y ∣ j then (p : ℤ) else 0) - 1 : ℤ) : ℂ) := by
          intro y hy
          have hdvd : per y ∣ j := (Finset.mem_filter.mp hy).2
          by_cases hpdvd : p * per y ∣ j
          · have hq0 : ((j / per y : ℕ) : ZMod p) = 0 := by
              obtain ⟨t, ht⟩ := hpdvd
              have h1 : per y * (j / per y) = per y * (p * t) := by
                rw [Nat.mul_div_cancel' hdvd, ht]; ring
              exact (ZMod.natCast_eq_zero_iff _ _).mpr
                ⟨t, Nat.eq_of_mul_eq_mul_left (hper_pos y) h1⟩
            simp only [hq0, zero_mul, ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_univ,
              ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, nsmul_eq_mul, mul_one,
              hpdvd, ↓reduceIte, Int.cast_sub, Int.cast_natCast, Int.cast_one]
            rw [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
          · have hq0 : ((j / per y : ℕ) : ZMod p) ≠ 0 := by
              intro h0
              obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h0
              apply hpdvd
              refine ⟨t, ?_⟩
              have h1 := Nat.mul_div_cancel' hdvd
              rw [ht] at h1; linarith
            let qu : (ZMod p)ˣ := Units.mk0 ((j / per y : ℕ) : ZMod p) hq0
            have hperm : (∑ c : (ZMod p)ˣ, ω ^ (((j / per y : ℕ) : ZMod p) * (c : ZMod p)).val) =
                ∑ t ∈ Finset.univ.erase (0 : ZMod p), ω ^ t.val := by
              refine Finset.sum_bij (fun c _ => (qu * c : (ZMod p)ˣ).val)
                (fun c _ => Finset.mem_erase.mpr ⟨(qu * c).ne_zero, Finset.mem_univ _⟩)
                (fun c₁ _ c₂ _ h => mul_left_cancel (Units.ext h))
                (fun t ht => ⟨qu⁻¹ * Units.mk0 t (Finset.mem_erase.mp ht).1, Finset.mem_univ _,
                  by simp⟩)
                (fun c _ => rfl)
            rw [hperm, sum_zmod_units_pow_eq_neg_one hω hω1]
            simp [hpdvd]
        rw [Finset.sum_congr rfl hinner, ← Int.cast_sum]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not S₁ (fun y => per y ∣ j)]
        have hzero : (∑ y ∈ S₁.filter (fun y => ¬ per y ∣ j),
            ((if p * per y ∣ j then (p : ℤ) else 0) - (if per y ∣ j then (1 : ℤ) else 0))) = 0 :=
          Finset.sum_eq_zero fun y hy => by
            have hndvd : ¬ per y ∣ j := (Finset.mem_filter.mp hy).2
            have hnp : ¬ p * per y ∣ j := fun h => hndvd (dvd_of_mul_left_dvd h)
            simp [hndvd, hnp]
        rw [hzero, add_zero]
        exact Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_filter.mp hy).2]
      rw [hpart0, hpart1, map_add, hL₀_c, hL₁_c, Int.cast_add]

end EulerApprox

/-! ### Moment Zeta Series `momentZetaSeries` and Integer Coefficients `momentZetaCoeff` -/

section MomentZetaSeries

/-- Recursive coefficients of `exp(∑_{j ≥ 1} M(j) X^j / j)` over `ℚ`. -/
def expSeriesCoeff (M : ℕ → ℤ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    ((n + 1 : ℕ) : ℚ)⁻¹ *
      ∑ j : Fin (n + 1), (M (j.val + 1) : ℚ) * expSeriesCoeff M (n - j.val)
termination_by n => n

@[simp]
lemma expSeriesCoeff_zero (M : ℕ → ℤ) : expSeriesCoeff M 0 = 1 := by
  simp [expSeriesCoeff]

lemma expSeriesCoeff_succ (M : ℕ → ℤ) (n : ℕ) :
    expSeriesCoeff M (n + 1) =
      ((n + 1 : ℕ) : ℚ)⁻¹ *
        ∑ j : Fin (n + 1), (M (j.val + 1) : ℚ) * expSeriesCoeff M (n - j.val) := by
  rw [expSeriesCoeff]

/-- The moment zeta series `Z_{2k}(T) = exp(∑_{m ≥ 1} M_{2k}(m) T^m / m) ∈ ℚ[[T]]`. -/
def momentZetaSeries (p d n k : ℕ) [Fact p.Prime] : PowerSeries ℚ :=
  PowerSeries.mk (expSeriesCoeff (fun m => hyperKloostermanMoment p d n k m))

@[simp]
lemma constantCoeff_momentZetaSeries (p d n k : ℕ) [Fact p.Prime] :
    PowerSeries.constantCoeff (momentZetaSeries p d n k) = 1 := by
  simp [momentZetaSeries]

/-- Logarithmic-derivative differential equation for `momentZetaSeries`. -/
theorem X_mul_derivative_momentZetaSeries (p d n k : ℕ) [Fact p.Prime] :
    PowerSeries.X * PowerSeries.derivative (momentZetaSeries p d n k) =
      PowerSeries.mk (fun m => if m = 0 then 0 else (hyperKloostermanMoment p d n k m : ℚ)) *
        momentZetaSeries p d n k := by
  ext m
  cases m with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    simp only [PowerSeries.coeff_mk, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero,
      momentZetaSeries]
    rw [expSeriesCoeff_succ, mul_comm, ← Nat.cast_succ,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)),
      Fin.sum_univ_eq_sum_range
        (fun j => (hyperKloostermanMoment p d n k (j + 1) : ℚ) *
          expSeriesCoeff (fun m => hyperKloostermanMoment p d n k m) (r - j)) (r + 1)]
    exact Finset.sum_congr rfl fun j _ => by congr 2; omega

/-- Every coefficient of `momentZetaSeries p d n k` is an integer. -/
theorem exists_int_coeff_momentZetaSeries (p d n k : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, ∃ z : ℤ, PowerSeries.coeff m (momentZetaSeries p d n k) = (z : ℚ) :=
  coeff_exp_int_of_euler_factors (fun m => hyperKloostermanMoment p d n k m)
    (momentZetaSeries p d n k) (constantCoeff_momentZetaSeries p d n k)
    (X_mul_derivative_momentZetaSeries p d n k) (exists_euler_approx_moment p d n k)

/-- Exact integer coefficients of `momentZetaSeries p d n k`. -/
def momentZetaCoeff (p d n k : ℕ) [Fact p.Prime] (m : ℕ) : ℤ :=
  (exists_int_coeff_momentZetaSeries p d n k m).choose

@[simp]
theorem coeff_momentZetaSeries_eq_intCast (p d n k m : ℕ) [Fact p.Prime] :
    PowerSeries.coeff m (momentZetaSeries p d n k) = (momentZetaCoeff p d n k m : ℚ) :=
  (exists_int_coeff_momentZetaSeries p d n k m).choose_spec

@[simp]
theorem momentZetaCoeff_zero (p d n k : ℕ) [Fact p.Prime] :
    momentZetaCoeff p d n k 0 = 1 := by
  have h := coeff_momentZetaSeries_eq_intCast p d n k 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_momentZetaSeries] at h
  exact_mod_cast h.symm

/-- Exponential archimedean growth bound for `momentZetaCoeff`. -/
theorem abs_momentZetaCoeff_le (p d n k : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, |(momentZetaCoeff p d n k m : ℝ)| ≤ C ^ m := by
  let d' := max 1 d
  let C : ℝ := ((p ^ d' : ℝ)) ^ (1 + 2 * k * n)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hC : 1 ≤ C := one_le_pow₀ (one_le_pow₀ hp1)
  have hM_le : ∀ j : ℕ, (hyperKloostermanMoment p d n k j : ℝ) ≤ C ^ j := by
    intro j
    by_cases hd : 1 ≤ d
    · have h1 := hyperKloostermanMoment_le (p := p) (d := d) (n := n) (k := k) (m := j) hd
      simpa [C, d', max_eq_right hd] using (Int.cast_le (R := ℝ)).mpr h1
    · have hd0 : d = 0 := by omega
      subst hd0
      have heq_m : hyperKloostermanMoment p 0 n k j = hyperKloostermanMoment p 1 n k j := rfl
      rw [heq_m]
      have h1 := hyperKloostermanMoment_le (p := p) (d := 1) (n := n) (k := k) (m := j) le_rfl
      simpa [C, d'] using (Int.cast_le (R := ℝ)).mpr h1
  have hnonneg : ∀ m : ℕ, (0 : ℝ) ≤ (momentZetaCoeff p d n k m : ℝ) := fun m => by
    have hq := coeff_nonneg_of_X_mul_derivative (fun m => hyperKloostermanMoment p d n k m)
      (momentZetaSeries p d n k) (constantCoeff_momentZetaSeries p d n k)
      (X_mul_derivative_momentZetaSeries p d n k)
      (fun j _ => hyperKloostermanMoment_nonneg p d n k j) m
    rw [coeff_momentZetaSeries_eq_intCast] at hq
    exact_mod_cast hq
  have hbound : ∀ m : ℕ, (momentZetaCoeff p d n k m : ℝ) ≤ C ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp
      | succ r =>
        have hrec_q : ((momentZetaCoeff p d n k (r + 1) : ℤ) : ℚ) =
            ((r + 1 : ℕ) : ℚ)⁻¹ *
              ∑ j : Fin (r + 1),
                (hyperKloostermanMoment p d n k (j.val + 1) : ℚ) *
                  ((momentZetaCoeff p d n k (r - j.val) : ℤ) : ℚ) := by
          have h1 := coeff_momentZetaSeries_eq_intCast p d n k (r + 1)
          rw [momentZetaSeries, PowerSeries.coeff_mk, expSeriesCoeff_succ] at h1
          rw [← h1]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have h2 := coeff_momentZetaSeries_eq_intCast p d n k (r - j.val)
          rw [momentZetaSeries, PowerSeries.coeff_mk] at h2
          rw [h2]
        have hrec : (momentZetaCoeff p d n k (r + 1) : ℝ) =
            ((r + 1 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin (r + 1),
                (hyperKloostermanMoment p d n k (j.val + 1) : ℝ) *
                  (momentZetaCoeff p d n k (r - j.val) : ℝ) := by
          simpa using congr_arg (Rat.cast (K := ℝ)) hrec_q
        rw [hrec]
        have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
        calc
          ((r + 1 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin (r + 1),
                (hyperKloostermanMoment p d n k (j.val + 1) : ℝ) *
                  (momentZetaCoeff p d n k (r - j.val) : ℝ)
            ≤ ((r + 1 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin (r + 1), C ^ (r + 1) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
                (inv_nonneg.mpr hr_pos.le)
              calc
                (hyperKloostermanMoment p d n k (j.val + 1) : ℝ) *
                    (momentZetaCoeff p d n k (r - j.val) : ℝ)
                  ≤ C ^ (j.val + 1) * C ^ (r - j.val) :=
                    mul_le_mul (hM_le (j.val + 1)) (ih (r - j.val) (by omega)) (hnonneg _)
                      (pow_nonneg (le_trans zero_le_one hC) _)
                _ = C ^ (r + 1) := by rw [← pow_add]; congr 1; omega
          _ = C ^ (r + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hr_pos.ne']
  exact ⟨C, hC, fun m => by rw [abs_of_nonneg (hnonneg m)]; exact hbound m⟩

/-- Lower bound `M_{2k}(m) / m ≤ momentZetaCoeff p d n k m` for all `m ≥ 1`. -/
theorem moment_div_le_momentZetaCoeff {p d n k m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (hyperKloostermanMoment p d n k m : ℝ) / (m : ℝ) ≤ (momentZetaCoeff p d n k m : ℝ) := by
  have hq := div_le_coeff_of_X_mul_derivative (fun m => hyperKloostermanMoment p d n k m)
    (momentZetaSeries p d n k) (constantCoeff_momentZetaSeries p d n k)
    (X_mul_derivative_momentZetaSeries p d n k)
    (fun j _ => hyperKloostermanMoment_nonneg p d n k j) m hm
  rw [coeff_momentZetaSeries_eq_intCast] at hq
  exact_mod_cast hq

end MomentZetaSeries

end Dwork

end
