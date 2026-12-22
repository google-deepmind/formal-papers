module

public import PaperLib.Algebra.Order.SimplicialDimensionGroup.Basic
public import PaperLib.Algebra.Order.SimplicialDimensionGroup.Unimodular
public import TauCeti.NumberTheory.Supernatural

/-!
# Glimm's Supernatural UHF Dimension Invariant and Bratteli Diagrams

This module formalizes supernatural rational subgroups `ℚ(s) ⊆ ℚ`
(`TauCeti.Supernatural.ratSubgroup`) as linearly ordered Archimedean dimension groups with unique
normalized state, Glimm's scaled, unital, and unscaled supernatural classification theorems with
prime-exponent characterization and separation witnesses, and Bratteli diagrams
(`Order.BratteliDiagram`) together with their simplicial `K_0` dimension groups, projective tracial
state simplices, and order-unit simplicity of primitive unital Bratteli diagrams.

## Main declarations
- `TauCeti.Supernatural.ratSubgroup`, `TauCeti.Supernatural.unitElem`,
  `TauCeti.Supernatural.canonicalState`, `TauCeti.Supernatural.ratSubgroupOrderEmbedding`,
  `TauCeti.Supernatural.intOrderAddMonoidIsoRatSubgroupOfNat`,
  `TauCeti.Supernatural.isAddCyclic_ratSubgroup_iff`
- `TauCeti.Supernatural.coe_orderAddMonoidIso_eq_mul`,
  `TauCeti.Supernatural.mul_mem_ratSubgroup_iff`, `TauCeti.Supernatural.preimage_mul_ratSubgroup`,
  `TauCeti.Supernatural.scaledRatSubgroupOrderIso`,
  `TauCeti.Supernatural.exists_orderAddMonoidIso_nsmul_unitElem_iff`,
  `TauCeti.Supernatural.exists_orderAddMonoidIso_unitElem_iff`,
  `TauCeti.Supernatural.nonempty_orderAddMonoidIso_ratSubgroup_iff`,
  `TauCeti.Supernatural.exists_ofNat_mul_eq_iff`,
  `TauCeti.Supernatural.nonempty_orderAddMonoidIso_ratSubgroup_iff_primes`,
  `TauCeti.Supernatural.dyadicSupernatural`, `TauCeti.Supernatural.triadicSupernatural`,
  `TauCeti.Supernatural.isEmpty_orderAddMonoidIso_dyadic_triadic`,
  `TauCeti.Supernatural.nonempty_orderAddMonoidIso_dyadic_mul_three`,
  `TauCeti.Supernatural.not_exists_unit_preserving_iso_dyadic_mul_three`
- `Order.BratteliDiagram`, `Order.BratteliDiagram.stageDim`, `Order.BratteliDiagram.IsUnital`,
  `Order.BratteliDiagram.IsPrimitive`, `Order.BratteliDiagram.DimensionGroup`,
  `Order.BratteliDiagram.orderUnit`, `Order.BratteliDiagram.dimensionStateEquivWeightSeq`,
  `Order.BratteliDiagram.isOrderUnit_of_pos`, `Order.BratteliDiagram.dimensionState_pos_of_pos`,
  `Order.stationaryAllOnesBratteli`, `Order.decoupledDyadicBratteli`,
  `Order.pos_and_not_isOrderUnit_decoupledDyadicBratteli`
-/

@[expose] public section
namespace TauCeti.Supernatural

/-- The supernatural rational subgroup `ℚ(s) ⊆ ℚ` consisting of all rational numbers `q : ℚ` whose
reduced positive denominator divides the supernatural number `s`. -/
def ratSubgroup (s : Supernatural) : AddSubgroup ℚ where
  carrier := {q : ℚ | ofNat ⟨q.den, q.den_pos⟩ ≤ s}
  zero_mem' := by
    have h0 : ofNat ⟨(0 : ℚ).den, (0 : ℚ).den_pos⟩ = ofNat 1 :=
      congrArg ofNat (PNat.eq Rat.den_zero)
    exact (h0.trans (ofNat_one.trans one_eq_bot)).le.trans bot_le
  add_mem' {q₁ q₂} h₁ h₂ := by
    have hdvd : (⟨(q₁ + q₂).den, (q₁ + q₂).den_pos⟩ : ℕ+) ∣
        PNat.lcm (⟨q₁.den, q₁.den_pos⟩ : ℕ+) (⟨q₂.den, q₂.den_pos⟩ : ℕ+) :=
      PNat.dvd_iff.mpr (Rat.add_den_dvd_lcm q₁ q₂)
    exact (ofNat_le_ofNat_iff.mpr hdvd).trans ((ofNat_lcm _ _).trans_le (sup_le h₁ h₂))
  neg_mem' {q} h := by
    have hneg : ofNat ⟨(-q).den, (-q).den_pos⟩ = ofNat ⟨q.den, q.den_pos⟩ :=
      congrArg ofNat (PNat.eq (Rat.neg_den q))
    exact hneg.le.trans h

/-- Definitional unfolding of the carrier of `TauCeti.Supernatural.ratSubgroup`. -/
theorem ratSubgroup_def (s : Supernatural) :
    (ratSubgroup s : Set ℚ) = {q : ℚ | ofNat ⟨q.den, q.den_pos⟩ ≤ s} := rfl

/-- Membership characterization for `ℚ(s)`: the reduced denominator divides `s`. -/
@[simp, grind =] theorem mem_ratSubgroup_iff {s : Supernatural} {q : ℚ} :
    q ∈ ratSubgroup s ↔ ofNat ⟨q.den, q.den_pos⟩ ≤ s := Iff.rfl

/-- Divisibility characterization of membership in `ℚ(s)`. -/
theorem mem_ratSubgroup_iff_dvd {s : Supernatural} {q : ℚ} :
    q ∈ ratSubgroup s ↔ ofNat ⟨q.den, q.den_pos⟩ ∣ s := by rw [dvd_iff_le, mem_ratSubgroup_iff]

/-- Fraction characterization of `ℚ(s)`: `q ∈ ℚ(s)` if and only if `q = a / d` for some `a : ℤ`
and `d : ℕ+` with `ofNat d ≤ s`. -/
theorem mem_ratSubgroup_iff_exists_div {s : Supernatural} {q : ℚ} :
    q ∈ ratSubgroup s ↔ ∃ (a : ℤ) (d : ℕ+), ofNat d ≤ s ∧ q = (a : ℚ) / (d : ℕ) := by
  refine ⟨fun hq ↦ ⟨q.num, ⟨q.den, q.den_pos⟩, hq, q.num_div_den.symm⟩, fun ⟨a, d, hd, hq⟩ ↦ ?_⟩
  subst hq; rw [mem_ratSubgroup_iff]
  have hdvd_int : (((a : ℚ) / (d : ℕ)).den : ℤ) ∣ (d : ℤ) := by
    have heq : (a : ℚ) / (d : ℕ) = Rat.divInt a (d : ℕ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast]
    rw [heq]; exact Rat.den_dvd a (d : ℕ)
  exact (ofNat_le_ofNat_iff.mpr (PNat.dvd_iff.mpr (Int.natCast_dvd_natCast.mp hdvd_int))).trans hd

/-- Every integer cast `(n : ℚ)` lies in `ℚ(s)`. -/
theorem intCast_mem_ratSubgroup (s : Supernatural) (n : ℤ) : (n : ℚ) ∈ ratSubgroup s :=
  mem_ratSubgroup_iff_exists_div.mpr ⟨n, 1, by rw [ofNat_one, one_eq_bot]; exact bot_le, by simp⟩

/-- Every natural number cast `(n : ℚ)` lies in `ℚ(s)`. -/
theorem natCast_mem_ratSubgroup (s : Supernatural) (n : ℕ) : (n : ℚ) ∈ ratSubgroup s := by
  exact_mod_cast intCast_mem_ratSubgroup s n

/-- The rational unit `(1 : ℚ)` lies in `ℚ(s)`. -/
theorem one_mem_ratSubgroup (s : Supernatural) : (1 : ℚ) ∈ ratSubgroup s := by
  exact_mod_cast intCast_mem_ratSubgroup s 1

/-- Canonical order unit `1_s = 1 ∈ ℚ(s)`. -/
def unitElem (s : Supernatural) : ratSubgroup s := ⟨1, one_mem_ratSubgroup s⟩

/-- Definitional unfolding of `TauCeti.Supernatural.unitElem`. -/
theorem unitElem_def (s : Supernatural) : unitElem s = ⟨1, one_mem_ratSubgroup s⟩ := rfl

/-- Coercion of `unitElem s` to `ℚ` equals `1`. -/
@[simp, grind =] theorem coe_unitElem (s : Supernatural) : (unitElem s : ℚ) = 1 := rfl

/-- `unitElem s` is strictly positive in `ℚ(s)`. -/
theorem unitElem_pos (s : Supernatural) : 0 < unitElem s := by change (0 : ℚ) < 1; exact zero_lt_one

/-- Every supernatural rational subgroup `ℚ(s)` is nontrivial (`0 ≠ 1_s`). -/
instance instNontrivialRatSubgroup (s : Supernatural) : Nontrivial (ratSubgroup s) :=
  ⟨⟨0, unitElem s, (unitElem_pos s).ne⟩⟩

/-- `ℚ(s)` inherits the Archimedean property from `ℚ`. -/
instance instArchimedeanRatSubgroup (s : Supernatural) : Archimedean (ratSubgroup s) :=
  Archimedean.comap (ratSubgroup s).subtype fun _ _ h ↦ h

/-- Every supernatural rational subgroup `ℚ(s)` is a dimension group. -/
theorem isDimensionGroup_ratSubgroup (s : Supernatural) : Order.IsDimensionGroup (ratSubgroup s) :=
  inferInstance

/-- `unitElem s` is an Archimedean order unit of `ℚ(s)`. -/
theorem isArchimedeanOrderUnit_unitElem (s : Supernatural) :
    Order.IsArchimedeanOrderUnit (unitElem s) :=
  (Order.archimedean_iff_isArchimedeanOrderUnit (unitElem_pos s)).mp inferInstance

/-- `unitElem s` is an order unit of `ℚ(s)`. -/
theorem isOrderUnit_unitElem (s : Supernatural) : Order.IsOrderUnit (unitElem s) :=
  (isArchimedeanOrderUnit_unitElem s).isOrderUnit

/-- Canonical normalized state `q ↦ (q : ℝ)` on `(ℚ(s), 1_s)`. -/
noncomputable def canonicalState (s : Supernatural) : Order.DimensionState (unitElem s) :=
  ⟨{ toAddMonoidHom := (Rat.castHom ℝ).toAddMonoidHom.comp (ratSubgroup s).subtype
     monotone' := fun _ _ hab ↦ Rat.cast_mono (K := ℝ) hab }, by simp⟩

/-- Definitional unfolding of `TauCeti.Supernatural.canonicalState`. -/
theorem canonicalState_def (s : Supernatural) : canonicalState s =
    ⟨{ toAddMonoidHom := (Rat.castHom ℝ).toAddMonoidHom.comp (ratSubgroup s).subtype
       monotone' := fun _ _ hab ↦ Rat.cast_mono (K := ℝ) hab }, by simp⟩ := rfl

/-- Evaluation of `canonicalState s` on `x : ℚ(s)` is the real cast `((x : ℚ) : ℝ)`. -/
@[simp, grind =] theorem canonicalState_apply (s : Supernatural) (x : ratSubgroup s) :
    (canonicalState s).val x = ((x : ℚ) : ℝ) := rfl

/-- `(ℚ(s), 1_s)` admits a unique normalized state, given by `canonicalState s`. -/
noncomputable instance instUniqueDimensionStateUnitElem (s : Supernatural) :
    Unique (Order.DimensionState (unitElem s)) where
  default := canonicalState s
  uniq t := (Order.subsingleton_dimensionState_of_linearOrder (unitElem s)).elim t _

/-- The normalized state space of `(ℚ(s), 1_s)` is the singleton `{x ↦ (x : ℝ)}`. -/
@[simp] theorem stateSpace_unitElem_eq_singleton (s : Supernatural) :
    Order.stateSpace (unitElem s) = {fun x : ratSubgroup s ↦ ((x : ℚ) : ℝ)} := by
  ext f; simp only [Order.mem_stateSpace_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨t, htu, htf⟩ ↦ ?_, fun hf ↦ ⟨(canonicalState s).val,
      (canonicalState s).property, hf.symm⟩⟩
  have heq := (instUniqueDimensionStateUnitElem s).uniq ⟨t, htu⟩
  exact htf.symm.trans (congrArg (fun u : Order.DimensionState (unitElem s) ↦ (u.val : _ → ℝ)) heq)

/-- Order-embedding property: `ℚ(s) ≤ ℚ(t)` as subgroups of `ℚ` if and only if `s ≤ t`. -/
@[simp, grind =] theorem ratSubgroup_le_ratSubgroup_iff {s t : Supernatural} :
    ratSubgroup s ≤ ratSubgroup t ↔ s ≤ t := by
  refine ⟨fun h ↦ le_iff.mpr fun p ↦ ?_, fun hst q hq ↦ (mem_ratSubgroup_iff.mp hq).trans hst⟩
  have hfin : ∀ e : ℕ, (e : ℕ∞) ≤ s p → (e : ℕ∞) ≤ t p := fun e he ↦ by
    let d : ℕ+ := (p : ℕ+) ^ e
    have hd_le : ofNat d ≤ s := by
      rw [ofNat_prime_pow]; exact (primePower_le_iff p (e : ℕ∞) s).mpr he
    have hmem_t : ((d : ℕ) : ℚ)⁻¹ ∈ ratSubgroup t :=
      h (mem_ratSubgroup_iff_exists_div.mpr ⟨1, d, hd_le, by simp⟩)
    rw [mem_ratSubgroup_iff] at hmem_t
    have hden : (⟨(((d : ℕ) : ℚ)⁻¹).den, (((d : ℕ) : ℚ)⁻¹).den_pos⟩ : ℕ+) = d :=
      PNat.eq (Rat.inv_natCast_den_of_pos d.pos)
    have hd_t : primePower p (e : ℕ∞) ≤ t := by
      rw [← ofNat_prime_pow]; exact (congrArg ofNat hden).symm.le.trans hmem_t
    exact (primePower_le_iff p (e : ℕ∞) t).mp hd_t
  cases hsp : s p with
  | top =>
    refine le_of_forall_lt fun x hx ↦ ?_
    rcases x with _ | e
    · exact (lt_irrefl ⊤ hx).elim
    · exact lt_of_lt_of_le ENat.natCast_lt_succ (by
        simpa [Nat.cast_add, Nat.cast_one] using hfin (e + 1) (hsp ▸ le_top))
  | coe e => exact hfin e (hsp ▸ le_rfl)

/-- Divisibility characterization of subgroup inclusion: `ℚ(s) ≤ ℚ(t) ↔ s ∣ t`. -/
theorem ratSubgroup_le_ratSubgroup_iff_dvd {s t : Supernatural} :
    ratSubgroup s ≤ ratSubgroup t ↔ s ∣ t := by rw [dvd_iff_le, ratSubgroup_le_ratSubgroup_iff]

/-- Injectivity of `ratSubgroup`: `ℚ(s) = ℚ(t)` if and only if `s = t`. -/
@[simp, grind =] theorem ratSubgroup_inj {s t : Supernatural} :
    ratSubgroup s = ratSubgroup t ↔ s = t :=
  ⟨fun h ↦ le_antisymm (ratSubgroup_le_ratSubgroup_iff.mp h.le)
    (ratSubgroup_le_ratSubgroup_iff.mp h.ge), fun h ↦ h ▸ rfl⟩

/-- `TauCeti.Supernatural.ratSubgroup` is injective. -/
theorem ratSubgroup_injective : Function.Injective ratSubgroup := fun _ _ ↦ ratSubgroup_inj.mp

/-- Order-embedding bundling `s ↦ ℚ(s)` from `Supernatural` into `AddSubgroup ℚ`. -/
def ratSubgroupOrderEmbedding : Supernatural ↪o AddSubgroup ℚ where
  toFun := ratSubgroup
  inj' := ratSubgroup_injective
  map_rel_iff' := ratSubgroup_le_ratSubgroup_iff

/-- Evaluation of `ratSubgroupOrderEmbedding` returns `ratSubgroup s`. -/
@[simp] theorem ratSubgroupOrderEmbedding_apply (s : Supernatural) :
    ratSubgroupOrderEmbedding s = ratSubgroup s := rfl

/-- Canonical ordered additive group isomorphism `ℤ ≃+o ℚ(ofNat m)` sending `n ↦ n / m`. -/
def intOrderAddMonoidIsoRatSubgroupOfNat (m : ℕ+) : ℤ ≃+o ratSubgroup (ofNat m) where
  toFun n := ⟨(n : ℚ) / (m : ℕ), mem_ratSubgroup_iff_exists_div.mpr ⟨n, m, le_rfl, rfl⟩⟩
  invFun q := q.val.num * ((m : ℕ) / q.val.den : ℕ)
  left_inv n := by
    have hm_ne : ((m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
    set q : ℚ := (n : ℚ) / (m : ℕ)
    have hdvd : q.den ∣ (m : ℕ) := Int.natCast_dvd_natCast.mp (by
      have heq : q = Rat.divInt n (m : ℕ) := by rw [Rat.divInt_eq_div, Int.cast_natCast]
      rw [heq]; exact Rat.den_dvd n (m : ℕ))
    have hq_den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    have hnum : (q.num : ℚ) = q * (q.den : ℚ) := ((eq_div_iff hq_den).mp q.num_div_den.symm).symm
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_mul, Int.cast_natCast, Rat.natCast_div _ _ hdvd, hnum]
    dsimp [q]; field_simp [hm_ne, hq_den]
  right_inv q := by
    ext; have hm_ne : ((m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
    have hdvd_nat : q.val.den ∣ (m : ℕ) := PNat.dvd_iff.mp (ofNat_le_ofNat_iff.mp q.property)
    have hq_den : (q.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.val.den_ne_zero
    have hnum : (q.val.num : ℚ) = q.val * (q.val.den : ℚ) :=
      ((eq_div_iff hq_den).mp q.val.num_div_den.symm).symm
    change (((q.val.num * (((m : ℕ) / q.val.den : ℕ) : ℤ) : ℤ) : ℚ) / (m : ℕ)) = q.val
    rw [Int.cast_mul, Int.cast_natCast, Rat.natCast_div _ _ hdvd_nat, hnum]
    field_simp [hm_ne, hq_den]
  map_add' _ _ := by ext; push_cast; ring
  map_le_map_iff' {a b} := by
    change (a : ℚ) / (m : ℕ) ≤ (b : ℚ) / (m : ℕ) ↔ a ≤ b
    rw [div_le_div_iff_of_pos_right (Nat.cast_pos.mpr m.pos), Int.cast_le]

/-- Underlying rational value of `intOrderAddMonoidIsoRatSubgroupOfNat m n` is `n / m`. -/
@[simp] theorem coe_intOrderAddMonoidIsoRatSubgroupOfNat_apply (m : ℕ+) (n : ℤ) :
    (intOrderAddMonoidIsoRatSubgroupOfNat m n : ℚ) = (n : ℚ) / (m : ℕ) := rfl

/-- Cyclicity characterization: `ℚ(s)` is additively cyclic if and only if `s` is natural. -/
@[simp] theorem isAddCyclic_ratSubgroup_iff {s : Supernatural} :
    IsAddCyclic (ratSubgroup s) ↔ s.IsNatural := by
  rw [isNatural_def]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸
    (intOrderAddMonoidIsoRatSubgroupOfNat m).toAddEquiv.isAddCyclic.mp inferInstance⟩
  let d₀ : ℕ+ := ⟨g.val.den, g.val.den_pos⟩
  have hle_sub : ratSubgroup s ≤ ratSubgroup (ofNat d₀) := fun q hq ↦ by
    obtain ⟨n, hn⟩ := hg ⟨q, hq⟩
    have hqn : q = n • g.val := by simpa using (congrArg Subtype.val hn).symm
    rw [hqn, zsmul_eq_mul, mem_ratSubgroup_iff_exists_div]
    refine ⟨n * g.val.num, d₀, le_rfl, ?_⟩
    change (n : ℚ) * g.val = ((n * g.val.num : ℤ) : ℚ) / (g.val.den : ℚ)
    rw [Int.cast_mul, mul_div_assoc, g.val.num_div_den]
  have hs_le : s ≤ ofNat d₀ := ratSubgroup_le_ratSubgroup_iff.mp hle_sub
  rw [← isNatural_def, isNatural_iff]
  obtain ⟨hfin_d, htop_d⟩ := isNatural_iff.mp (isNatural_ofNat d₀)
  refine ⟨hfin_d.subset fun p hp ↦ ?_, fun p hp_top ↦ htop_d p (top_unique (hp_top ▸ hs_le p))⟩
  rw [mem_support] at hp ⊢
  exact fun hp0 ↦ hp (le_bot_iff.mp ((hs_le p).trans_eq hp0))

/-- Every additive homomorphism `φ : ℚ(s) →+ ℚ(t)` acts on `ℚ` by `(φ (unitElem s) : ℚ) * x`. -/
theorem coe_addMonoidHom_eq_mul {s t : Supernatural} (φ : ratSubgroup s →+ ratSubgroup t)
    (x : ratSubgroup s) : (φ x : ℚ) = (φ (unitElem s) : ℚ) * (x : ℚ) := by
  have hd_ne : (x.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.val.den_ne_zero
  have hnum : (x.val.den : ℚ) * x.val = (x.val.num : ℚ) := by
    rw [mul_comm]; exact (eq_div_iff hd_ne).mp x.val.num_div_den.symm
  have hmul : x.val.den • x = x.val.num • unitElem s := by
    ext; change (x.val.den : ℚ) * x.val = (x.val.num : ℚ) * 1; rw [mul_one, hnum]
  have hmap := congrArg (fun y : ratSubgroup t ↦ (y : ℚ)) (congrArg φ hmul)
  rw [map_nsmul, map_zsmul] at hmap
  change (x.val.den : ℚ) * (φ x : ℚ) = (x.val.num : ℚ) * (φ (unitElem s) : ℚ) at hmap
  exact mul_left_cancel₀ hd_ne (hmap.trans (by rw [← hnum]; ring))

/-- Rigidity of ordered group isomorphisms `φ : ℚ(s) ≃+o ℚ(t)`: `(φ x : ℚ) = φ(1_s) * x`. -/
theorem coe_orderAddMonoidIso_eq_mul {s t : Supernatural} (φ : ratSubgroup s ≃+o ratSubgroup t)
    (x : ratSubgroup s) : (φ x : ℚ) = (φ (unitElem s) : ℚ) * (x : ℚ) :=
  coe_addMonoidHom_eq_mul φ.toAddEquiv.toAddMonoidHom x

/-- Under any `φ : ℚ(s) ≃+o ℚ(t)`, `(φ (unitElem s) : ℚ)` is strictly positive. -/
theorem orderAddMonoidIso_unitElem_pos {s t : Supernatural}
    (φ : ratSubgroup s ≃+o ratSubgroup t) : 0 < (φ (unitElem s) : ℚ) := by
  have hpos : φ 0 < φ (unitElem s) := φ.toOrderIso.strictMono (unitElem_pos s)
  rwa [map_zero] at hpos

/-- Scaled preimage identity: for any `c : ℕ+` and supernatural `u`, a rational `x : ℚ` satisfies
`(c : ℚ) * x ∈ ℚ(u)` if and only if `x ∈ ℚ(ofNat c * u)`. -/
theorem mul_mem_ratSubgroup_iff {c : ℕ+} {u : Supernatural} {x : ℚ} :
    ((c : ℕ) : ℚ) * x ∈ ratSubgroup u ↔ x ∈ ratSubgroup (ofNat c * u) := by
  have hc_ne : ((c : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.ne_zero
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨a, d, hd, hcx⟩ := mem_ratSubgroup_iff_exists_div.mp hx
    refine mem_ratSubgroup_iff_exists_div.mpr ⟨a, c * d, ?_, ?_⟩
    · rw [ofNat_mul]; exact le_iff.mpr fun p ↦ add_le_add_right (le_iff.mp hd p) (ofNat c p)
    · have hd_ne : ((d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
      apply mul_left_cancel₀ hc_ne
      rw [hcx, PNat.mul_coe, Nat.cast_mul]; field_simp [hc_ne, hd_ne]
  · obtain ⟨a, D, hD, rfl⟩ := mem_ratSubgroup_iff_exists_div.mp hx
    let g : ℕ+ := PNat.gcd c D
    have hg_dvd_c : (g : ℕ) ∣ (c : ℕ) := PNat.dvd_iff.mp (PNat.gcd_dvd_left c D)
    have hg_dvd_D : (g : ℕ) ∣ (D : ℕ) := PNat.dvd_iff.mp (PNat.gcd_dvd_right c D)
    let d : ℕ+ := ⟨(D : ℕ) / (g : ℕ), Nat.div_pos (Nat.le_of_dvd D.pos hg_dvd_D) g.pos⟩
    refine mem_ratSubgroup_iff_exists_div.mpr ⟨(((c : ℕ) / (g : ℕ) : ℕ) : ℤ) * a, d, ?_, ?_⟩
    · refine le_iff.mpr fun p ↦ ?_
      have hDp : ofNat D p ≤ ofNat c p + u p := by simpa [mul_apply] using le_iff.mp hD p
      rw [ofNat_apply_eq_factorization d p]
      rw [ofNat_apply_eq_factorization D p, ofNat_apply_eq_factorization c p] at hDp
      have hfac_d : (d : ℕ).factorization p.val =
          (D : ℕ).factorization p.val -
            min ((c : ℕ).factorization p.val) ((D : ℕ).factorization p.val) := by
        rw [show (d : ℕ) = (D : ℕ) / Nat.gcd (c : ℕ) (D : ℕ) from rfl,
          Nat.factorization_div (Nat.gcd_dvd_right _ _), Finsupp.tsub_apply,
          Nat.factorization_gcd c.ne_zero D.ne_zero, Finsupp.inf_apply]
      rw [hfac_d]
      by_cases hle : (D : ℕ).factorization p.val ≤ (c : ℕ).factorization p.val
      · rw [min_eq_right hle, Nat.sub_self, Nat.cast_zero]; exact bot_le
      · push Not at hle; rw [min_eq_left hle.le]
        have hadd : (((D : ℕ).factorization p.val - (c : ℕ).factorization p.val : ℕ) : ℕ∞) +
            ((c : ℕ).factorization p.val : ℕ∞) ≤ ((c : ℕ).factorization p.val : ℕ∞) + u p := by
          rwa [← Nat.cast_add, Nat.sub_add_cancel hle.le]
        rw [add_comm] at hadd
        exact (WithTop.add_le_add_iff_left (ENat.natCast_ne_top _)).mp hadd
    · have hg_ne : ((g : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr g.ne_zero
      have hD_ne : ((D : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr D.ne_zero
      have hd_cast : ((d : ℕ) : ℚ) = ((D : ℕ) : ℚ) / ((g : ℕ) : ℚ) :=
        Rat.natCast_div (D : ℕ) (g : ℕ) hg_dvd_D
      rw [Int.cast_mul, Int.cast_natCast, Rat.natCast_div (c : ℕ) (g : ℕ) hg_dvd_c, hd_cast]
      field_simp [hc_ne, hg_ne, hD_ne]

/-- Scaled preimage set equality `{x : ℚ | (c : ℚ) * x ∈ ℚ(u)} = ℚ(ofNat c * u)`. -/
theorem preimage_mul_ratSubgroup (c : ℕ+) (u : Supernatural) :
    {x : ℚ | ((c : ℕ) : ℚ) * x ∈ ratSubgroup u} = (ratSubgroup (ofNat c * u) : Set ℚ) :=
  Set.ext fun _ ↦ mul_mem_ratSubgroup_iff

/-- Scaled membership transfer across `ofNat k * s = ofNat m * t`. -/
theorem mul_div_mem_ratSubgroup {s t : Supernatural} {k m : ℕ+} (h : ofNat k * s = ofNat m * t)
    {x : ℚ} (hx : x ∈ ratSubgroup s) : ((m : ℕ) : ℚ) / ((k : ℕ) : ℚ) * x ∈ ratSubgroup t := by
  have hk_ne : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  have hmem : x / ((k : ℕ) : ℚ) ∈ ratSubgroup (ofNat k * s) := by
    rwa [← mul_mem_ratSubgroup_iff, mul_div_cancel₀ _ hk_ne]
  rw [h, ← mul_mem_ratSubgroup_iff] at hmem
  convert hmem using 1; ring

/-- Explicit scaled ordered group isomorphism `ℚ(s) ≃+o ℚ(t)` (`x ↦ (m / k) * x`) induced by
`ofNat k * s = ofNat m * t`. -/
def scaledRatSubgroupOrderIso {s t : Supernatural} {k m : ℕ+} (h : ofNat k * s = ofNat m * t) :
    ratSubgroup s ≃+o ratSubgroup t where
  toFun x := ⟨((m : ℕ) : ℚ) / ((k : ℕ) : ℚ) * x.val, mul_div_mem_ratSubgroup h x.property⟩
  invFun y := ⟨((k : ℕ) : ℚ) / ((m : ℕ) : ℚ) * y.val, mul_div_mem_ratSubgroup h.symm y.property⟩
  left_inv x := by
    ext; dsimp; field_simp [Nat.cast_ne_zero.mpr k.ne_zero, Nat.cast_ne_zero.mpr m.ne_zero]
  right_inv y := by
    ext; dsimp; field_simp [Nat.cast_ne_zero.mpr k.ne_zero, Nat.cast_ne_zero.mpr m.ne_zero]
  map_add' _ _ := by ext; dsimp; ring
  map_le_map_iff' {x₁ x₂} := by
    change ((m : ℕ) : ℚ) / ((k : ℕ) : ℚ) * x₁.val ≤ ((m : ℕ) : ℚ) / ((k : ℕ) : ℚ) * x₂.val ↔
      x₁.val ≤ x₂.val
    exact mul_le_mul_iff_right₀ (div_pos (Nat.cast_pos.mpr m.pos) (Nat.cast_pos.mpr k.pos))

/-- Forward evaluation of `scaledRatSubgroupOrderIso h` scales by `m / k`. -/
@[simp] theorem coe_scaledRatSubgroupOrderIso_apply {s t : Supernatural} {k m : ℕ+}
    (h : ofNat k * s = ofNat m * t) (x : ratSubgroup s) :
    (scaledRatSubgroupOrderIso h x : ℚ) = ((m : ℕ) : ℚ) / ((k : ℕ) : ℚ) * (x : ℚ) := rfl

/-- Inverse evaluation of `scaledRatSubgroupOrderIso h` scales by `k / m`. -/
@[simp] theorem coe_scaledRatSubgroupOrderIso_symm_apply {s t : Supernatural} {k m : ℕ+}
    (h : ofNat k * s = ofNat m * t) (y : ratSubgroup t) :
    ((scaledRatSubgroupOrderIso h).symm y : ℚ) = ((k : ℕ) : ℚ) / ((m : ℕ) : ℚ) * (y : ℚ) := rfl

/-- `scaledRatSubgroupOrderIso h` maps `k • 1_s` to `m • 1_t`. -/
@[simp] theorem scaledRatSubgroupOrderIso_nsmul_unitElem {s t : Supernatural} {k m : ℕ+}
    (h : ofNat k * s = ofNat m * t) :
    scaledRatSubgroupOrderIso h ((k : ℕ) • unitElem s) = (m : ℕ) • unitElem t := by
  ext; rw [coe_scaledRatSubgroupOrderIso_apply]
  change ((m : ℕ) : ℚ) / ((k : ℕ) : ℚ) * ((k : ℕ) * 1) = (m : ℕ) * 1
  field_simp [Nat.cast_ne_zero.mpr k.ne_zero]

/-- **Glimm's Scaled Classification Theorem**: there exists an ordered group isomorphism
`φ : ℚ(s) ≃+o ℚ(t)` mapping `k • 1_s ↦ m • 1_t` if and only if `ofNat k * s = ofNat m * t`. -/
theorem exists_orderAddMonoidIso_nsmul_unitElem_iff {s t : Supernatural} (k m : ℕ+) :
    (∃ φ : ratSubgroup s ≃+o ratSubgroup t, φ ((k : ℕ) • unitElem s) = (m : ℕ) • unitElem t) ↔
      ofNat k * s = ofNat m * t := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_,
    fun h ↦ ⟨scaledRatSubgroupOrderIso h, scaledRatSubgroupOrderIso_nsmul_unitElem h⟩⟩
  have hk_ne : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  have hm_ne : ((m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
  have hr : (φ (unitElem s) : ℚ) = ((m : ℕ) : ℚ) / ((k : ℕ) : ℚ) := by
    have hval := congrArg (fun y : ratSubgroup t ↦ (y : ℚ)) hφ; rw [map_nsmul] at hval
    change ((k : ℕ) : ℚ) * (φ (unitElem s) : ℚ) = ((m : ℕ) : ℚ) * 1 at hval
    rw [mul_one, mul_comm] at hval; exact (eq_div_iff hk_ne).mpr hval
  apply ratSubgroup_inj.mp; ext x
  rw [← mul_mem_ratSubgroup_iff, ← mul_mem_ratSubgroup_iff]
  refine ⟨fun hkx ↦ ?_, fun hmx ↦ ?_⟩
  · let q : ratSubgroup s := ⟨((k : ℕ) : ℚ) * x, hkx⟩
    have hφq : (φ q : ℚ) = ((m : ℕ) : ℚ) * x := by
      rw [coe_orderAddMonoidIso_eq_mul φ q, hr]; dsimp [q]; field_simp [hk_ne]
    exact hφq ▸ (φ q).property
  · let w : ratSubgroup t := ⟨((m : ℕ) : ℚ) * x, hmx⟩
    let q : ratSubgroup s := φ.symm w
    have hval : ((m : ℕ) : ℚ) * x = ((m : ℕ) : ℚ) / ((k : ℕ) : ℚ) * (q : ℚ) := by
      have hv := congrArg (fun y : ratSubgroup t ↦ (y : ℚ)) (φ.apply_symm_apply w)
      rw [coe_orderAddMonoidIso_eq_mul φ q, hr] at hv; exact hv.symm
    have hqx : (q : ℚ) = ((k : ℕ) : ℚ) * x := mul_left_cancel₀ hm_ne <| calc
      ((m : ℕ) : ℚ) * (q : ℚ)
          = ((k : ℕ) : ℚ) * (((m : ℕ) : ℚ) / ((k : ℕ) : ℚ) * (q : ℚ)) := by field_simp [hk_ne]
      _ = ((k : ℕ) : ℚ) * (((m : ℕ) : ℚ) * x) := by rw [← hval]
      _ = ((m : ℕ) : ℚ) * (((k : ℕ) : ℚ) * x) := by ring
    exact hqx ▸ q.property

/-- **Glimm's Unital Classification Theorem**: `(ℚ(s), 1_s) ≅ (ℚ(t), 1_t)` as ordered abelian
groups with distinguished order unit if and only if `s = t`. -/
theorem exists_orderAddMonoidIso_unitElem_iff {s t : Supernatural} :
    (∃ φ : ratSubgroup s ≃+o ratSubgroup t, φ (unitElem s) = unitElem t) ↔ s = t := by
  have h1 := exists_orderAddMonoidIso_nsmul_unitElem_iff (s := s) (t := t) 1 1
  rwa [PNat.one_coe, one_smul, one_smul, ofNat_one, one_mul, one_mul] at h1

/-- **Unscaled (Morita / Stable) Classification**: `ℚ(s) ≃+o ℚ(t)` (without fixing the unit) if
and only if `ofNat k * s = ofNat m * t` for some `k, m : ℕ+`. -/
theorem nonempty_orderAddMonoidIso_ratSubgroup_iff {s t : Supernatural} :
    Nonempty (ratSubgroup s ≃+o ratSubgroup t) ↔ ∃ k m : ℕ+, ofNat k * s = ofNat m * t := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨k, m, hkm⟩ ↦ ⟨scaledRatSubgroupOrderIso hkm⟩⟩
  set r : ℚ := (φ (unitElem s) : ℚ)
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr (orderAddMonoidIso_unitElem_pos φ)
  let k : ℕ+ := ⟨r.den, r.den_pos⟩
  let m : ℕ+ := ⟨r.num.natAbs, Int.natAbs_pos.mpr hnum_pos.ne'⟩
  refine ⟨k, m, (exists_orderAddMonoidIso_nsmul_unitElem_iff k m).mp ⟨φ, ?_⟩⟩
  ext; rw [map_nsmul]; change ((k : ℕ) : ℚ) * r = ((m : ℕ) : ℚ) * 1
  have hm_cast : ((m : ℕ) : ℚ) = (r.num : ℚ) := by
    rw [← Int.cast_natCast, show ((m : ℕ) : ℤ) = r.num from Int.natAbs_of_nonneg hnum_pos.le]
  rw [mul_one, hm_cast, mul_comm]
  exact (eq_div_iff (Nat.cast_ne_zero.mpr k.ne_zero)).mp r.num_div_den.symm

private lemma isNatural_truncDiff {u v : Supernatural}
    (htop : ∀ p : Nat.Primes, u p < v p → v p ≠ ⊤)
    (hfin : {p : Nat.Primes | u p ≠ v p}.Finite) :
    (ofFun fun p ↦ if u p < v p then v p - u p else 0).IsNatural := by
  classical
  let f : Supernatural := ofFun fun p ↦ if u p < v p then v p - u p else 0
  have hf_app : ∀ p, f p = if u p < v p then v p - u p else 0 := fun p ↦ ofFun_apply _ p
  change f.IsNatural; rw [isNatural_iff]
  refine ⟨hfin.subset fun p hp ↦ ?_, fun p ↦ ?_⟩
  · rw [mem_support, hf_app] at hp
    by_cases hlt : u p < v p
    · exact hlt.ne
    · simp [hlt] at hp
  · rw [hf_app]
    by_cases hlt : u p < v p
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      exact fun hsub ↦ htop p hlt (top_unique (hsub ▸ tsub_le_self))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]; exact ENat.zero_ne_top

/-- Prime-exponent characterization of stable (unscaled) equivalence of supernatural numbers:
`∃ k m : ℕ+, ofNat k * s = ofNat m * t` holds if and only if `s` and `t` have the same infinite-
exponent primes and disagree at only finitely many primes. -/
theorem exists_ofNat_mul_eq_iff {s t : Supernatural} :
    (∃ k m : ℕ+, ofNat k * s = ofNat m * t) ↔
      ({p : Nat.Primes | s p = ⊤} = {p : Nat.Primes | t p = ⊤} ∧
        {p : Nat.Primes | s p ≠ t p}.Finite) := by
  refine ⟨fun ⟨k, m, hkm⟩ ↦ ?_, fun ⟨htop, hfin⟩ ↦ ?_⟩
  · have hp_eq : ∀ p : Nat.Primes, ofNat k p + s p = ofNat m p + t p := fun p ↦ by
      simpa [mul_apply] using congrArg (fun u : Supernatural ↦ u p) hkm
    refine ⟨Set.ext fun p ↦ ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      have hk_ne : ofNat k p ≠ ⊤ := by rw [ofNat_apply]; exact ENat.natCast_ne_top _
      have hm_ne : ofNat m p ≠ ⊤ := by rw [ofNat_apply]; exact ENat.natCast_ne_top _
      have heq := hp_eq p
      exact ⟨fun hsp ↦ (WithTop.add_eq_top.mp (by rw [hsp, add_top] at heq; exact heq.symm)
        ).resolve_left hm_ne,
        fun htp ↦ (WithTop.add_eq_top.mp (by rwa [htp, add_top] at heq)).resolve_left hk_ne⟩
    · obtain ⟨hfk, -⟩ := isNatural_iff.mp (isNatural_ofNat k)
      obtain ⟨hfm, -⟩ := isNatural_iff.mp (isNatural_ofNat m)
      refine (hfk.union hfm).subset fun p hp ↦ ?_
      simp only [Set.mem_ofPred_eq] at hp; simp only [Set.mem_union, mem_support]
      by_contra hnot; push Not at hnot
      have heq := hp_eq p; rw [hnot.1, hnot.2, zero_add, zero_add] at heq; exact hp heq
  · classical
    have htop_iff : ∀ p : Nat.Primes, s p = ⊤ ↔ t p = ⊤ := fun p ↦ Set.ext_iff.mp htop p
    have hfk_nat := isNatural_truncDiff (u := s) (v := t)
      (fun p hlt htop_t ↦ hlt.ne (((htop_iff p).mpr htop_t).trans htop_t.symm)) hfin
    have hfm_nat := isNatural_truncDiff (u := t) (v := s)
      (fun p hlt htop_s ↦ hlt.ne (((htop_iff p).mp htop_s).trans htop_s.symm))
      (hfin.subset fun _ hp ↦ Ne.symm hp)
    obtain ⟨k, hk⟩ := isNatural_def.mp hfk_nat
    obtain ⟨m, hm⟩ := isNatural_def.mp hfm_nat
    refine ⟨k, m, ?_⟩; rw [hk, hm]; ext p; rw [mul_apply, mul_apply, ofFun_apply, ofFun_apply]
    rcases lt_trichotomy (s p) (t p) with hlt | heq | hgt
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt),
        ite_eq_right_of_eq_false _ _ (eq_false (not_lt_of_gt hlt)),
        zero_add, tsub_add_cancel_of_le hlt.le]
    · simp [heq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt_of_gt hgt)),
        ite_eq_left_of_eq_true _ _ (eq_true hgt),
        zero_add, tsub_add_cancel_of_le hgt.le]

/-- Prime-exponent characterization of unscaled isomorphism `ℚ(s) ≃+o ℚ(t)`. -/
theorem nonempty_orderAddMonoidIso_ratSubgroup_iff_primes {s t : Supernatural} :
    Nonempty (ratSubgroup s ≃+o ratSubgroup t) ↔
      ({p : Nat.Primes | s p = ⊤} = {p : Nat.Primes | t p = ⊤} ∧
        {p : Nat.Primes | s p ≠ t p}.Finite) :=
  nonempty_orderAddMonoidIso_ratSubgroup_iff.trans exists_ofNat_mul_eq_iff

/-- The dyadic supernatural number `2^∞` (associated with the CAR / Fermion UHF algebra). -/
def dyadicSupernatural : Supernatural := primePower ⟨2, Nat.prime_two⟩ ⊤

/-- Definitional unfolding of `TauCeti.Supernatural.dyadicSupernatural`. -/
theorem dyadicSupernatural_def : dyadicSupernatural = primePower ⟨2, Nat.prime_two⟩ ⊤ := rfl

/-- The `2`-adic exponent of `dyadicSupernatural` is `⊤`. -/
@[simp] theorem dyadicSupernatural_apply_two : dyadicSupernatural ⟨2, Nat.prime_two⟩ = ⊤ :=
  primePower_apply_self _ _

/-- The triadic supernatural number `3^∞`. -/
def triadicSupernatural : Supernatural := primePower ⟨3, Nat.prime_three⟩ ⊤

/-- Definitional unfolding of `TauCeti.Supernatural.triadicSupernatural`. -/
theorem triadicSupernatural_def : triadicSupernatural = primePower ⟨3, Nat.prime_three⟩ ⊤ := rfl

/-- The `3`-adic exponent of `triadicSupernatural` is `⊤`. -/
@[simp] theorem triadicSupernatural_apply_three : triadicSupernatural ⟨3, Nat.prime_three⟩ = ⊤ :=
  primePower_apply_self _ _

/-- Separation witness (i): `ℚ(2^∞)` and `ℚ(3^∞)` admit no ordered group isomorphism. -/
theorem isEmpty_orderAddMonoidIso_dyadic_triadic :
    IsEmpty (ratSubgroup dyadicSupernatural ≃+o ratSubgroup triadicSupernatural) := by
  rw [← not_nonempty_iff, nonempty_orderAddMonoidIso_ratSubgroup_iff_primes]
  rintro ⟨htop, -⟩
  have hmem : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ {p : Nat.Primes | dyadicSupernatural p = ⊤} :=
    dyadicSupernatural_apply_two
  rw [htop] at hmem
  have h0 : triadicSupernatural ⟨2, Nat.prime_two⟩ = 0 :=
    primePower_apply_of_ne (Subtype.coe_ne_coe.mp (by decide)) ⊤
  exact ENat.zero_ne_top (h0.symm.trans hmem)

/-- Non-cyclicity of the dyadic rational subgroup `ℚ(2^∞)`. -/
theorem not_isAddCyclic_dyadicSupernatural : ¬ IsAddCyclic (ratSubgroup dyadicSupernatural) := by
  rw [isAddCyclic_ratSubgroup_iff]; exact not_isNatural_primePower_top ⟨2, Nat.prime_two⟩

/-- Separation witness (ii, positive part): `ℚ(2^∞)` and `ℚ(3 · 2^∞)` are isomorphic as unscaled
ordered abelian groups. -/
theorem nonempty_orderAddMonoidIso_dyadic_mul_three :
    Nonempty (ratSubgroup dyadicSupernatural ≃+o
      ratSubgroup (ofNat ⟨3, by decide⟩ * dyadicSupernatural)) :=
  nonempty_orderAddMonoidIso_ratSubgroup_iff.mpr ⟨⟨3, by decide⟩, 1, by rw [ofNat_one, one_mul]⟩

/-- Separation witness (ii, negative part): `ℚ(2^∞)` and `ℚ(3 · 2^∞)` are not unitally isomorphic
with respect to their canonical order units `1`. -/
theorem not_exists_unit_preserving_iso_dyadic_mul_three :
    ¬ ∃ φ : ratSubgroup dyadicSupernatural ≃+o
        ratSubgroup (ofNat ⟨3, by decide⟩ * dyadicSupernatural),
      φ (unitElem _) = unitElem _ := by
  rw [exists_orderAddMonoidIso_unitElem_iff]; intro heq
  let c3 : ℕ+ := ⟨3, by decide⟩; let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  have h3 : dyadicSupernatural p3 = (ofNat c3 * dyadicSupernatural) p3 :=
    congrArg (fun u : Supernatural ↦ u p3) heq
  have hl : dyadicSupernatural p3 = 0 :=
    primePower_apply_of_ne (Subtype.coe_ne_coe.mp (by decide)) ⊤
  have hr : (ofNat c3 * dyadicSupernatural) p3 = 1 := by
    rw [mul_apply (ofNat c3) dyadicSupernatural p3, hl, add_zero,
      ofNat_apply_eq_factorization c3 p3]
    exact congrArg Nat.cast (Nat.Prime.factorization_self Nat.prime_three)
  rw [hl, hr] at h3; exact zero_ne_one h3
end TauCeti.Supernatural

namespace Order
/-- A *Bratteli diagram* `B = (rank, mult, initDim)` consists of stage vertex ranks
`rank : ℕ → ℕ`, nonnegative integer multiplicity matrices
`mult k : Matrix (Fin (rank (k + 1))) (Fin (rank k)) ℕ`, and an initial vertex-size vector
`initDim : Fin (rank 0) → ℕ`. -/
@[ext]
structure BratteliDiagram where
  /-- Number of simple summands (vertices) at each stage `k : ℕ`. -/
  rank : ℕ → ℕ
  /-- Nonnegative integer multiplicity matrix from stage `k` to stage `k + 1`. -/
  mult : ∀ k : ℕ, Matrix (Fin (rank (k + 1))) (Fin (rank k)) ℕ
  /-- Initial summand-size vector at stage `0`. -/
  initDim : Fin (rank 0) → ℕ
namespace BratteliDiagram
/-- Integer-cast multiplicity matrix `M_k ∈ M_{r(k+1) × r(k)}(ℤ)`. -/
def intMult (B : BratteliDiagram) (k : ℕ) :
    Matrix (Fin (B.rank (k + 1))) (Fin (B.rank k)) ℤ := (B.mult k).map Nat.cast

/-- Definitional unfolding of `Order.BratteliDiagram.intMult`. -/
theorem intMult_def (B : BratteliDiagram) (k : ℕ) : B.intMult k = (B.mult k).map Nat.cast := rfl

/-- Entrywise evaluation of the integer multiplicity matrix `B.intMult k`. -/
@[simp, grind =] theorem intMult_apply (B : BratteliDiagram) (k : ℕ)
    (i : Fin (B.rank (k + 1))) (j : Fin (B.rank k)) :
    B.intMult k i j = (B.mult k i j : ℤ) := rfl

/-- Every entry of `B.intMult k` is nonnegative. -/
theorem intMult_nonneg (B : BratteliDiagram) (k : ℕ) (i : Fin (B.rank (k + 1)))
    (j : Fin (B.rank k)) : 0 ≤ B.intMult k i j := Nat.cast_nonneg _

/-- Integer-cast initial size vector `d_0 ∈ ℤ^{r(0)}`. -/
def intInitDim (B : BratteliDiagram) (j : Fin (B.rank 0)) : ℤ := (B.initDim j : ℤ)

/-- Definitional unfolding of `Order.BratteliDiagram.intInitDim`. -/
theorem intInitDim_def (B : BratteliDiagram) : B.intInitDim = fun j ↦ (B.initDim j : ℤ) := rfl

/-- Entrywise evaluation of `B.intInitDim`. -/
@[simp, grind =] theorem intInitDim_apply (B : BratteliDiagram) (j : Fin (B.rank 0)) :
    B.intInitDim j = (B.initDim j : ℤ) := rfl

/-- Propagated natural stage size vectors `d_k ∈ ℕ^{r(k)}` defined recursively by
`d_0 = B.initDim` and `d_{k+1} = M_k d_k`. -/
def stageDim (B : BratteliDiagram) : ∀ k : ℕ, Fin (B.rank k) → ℕ
  | 0 => B.initDim
  | k + 1 => (B.mult k).mulVec (stageDim B k)

/-- At stage `0`, `B.stageDim 0` equals `B.initDim`. -/
@[simp] theorem stageDim_zero (B : BratteliDiagram) : B.stageDim 0 = B.initDim := rfl

/-- Inductive step `B.stageDim (k + 1) = (B.mult k).mulVec (B.stageDim k)`. -/
@[simp] theorem stageDim_succ (B : BratteliDiagram) (k : ℕ) :
    B.stageDim (k + 1) = (B.mult k).mulVec (B.stageDim k) := rfl

/-- Integer-cast propagated stage size vector `d_k ∈ ℤ^{r(k)}`. -/
def intStageDim (B : BratteliDiagram) (k : ℕ) (i : Fin (B.rank k)) : ℤ := (B.stageDim k i : ℤ)

/-- Definitional unfolding of `Order.BratteliDiagram.intStageDim`. -/
theorem intStageDim_def (B : BratteliDiagram) (k : ℕ) :
    B.intStageDim k = fun i ↦ (B.stageDim k i : ℤ) := rfl

/-- Entrywise evaluation of `B.intStageDim k`. -/
@[simp, grind =] theorem intStageDim_apply (B : BratteliDiagram) (k : ℕ) (i : Fin (B.rank k)) :
    B.intStageDim k i = (B.stageDim k i : ℤ) := rfl

/-- At stage `0`, `B.intStageDim 0` equals `B.intInitDim`. -/
@[simp] theorem intStageDim_zero (B : BratteliDiagram) : B.intStageDim 0 = B.intInitDim := rfl

/-- Inductive step `B.intStageDim (k + 1) = (B.intMult k).mulVec (B.intStageDim k)`. -/
@[simp] theorem intStageDim_succ (B : BratteliDiagram) (k : ℕ) :
    B.intStageDim (k + 1) = (B.intMult k).mulVec (B.intStageDim k) := by
  ext i; simp [intStageDim, intMult, Matrix.mulVec, dotProduct]

/-- Transition propagation `M_{k-1} ⋯ M_0 d_0 = d_k` in `ℤ^{r(k)}`. -/
theorem simplicialTransMap_zero_intInitDim (B : BratteliDiagram) (k : ℕ) :
    simplicialTransMap B.rank B.intMult 0 k (Nat.zero_le k) B.intInitDim = B.intStageDim k := by
  induction k with
  | zero => rw [simplicialTransMap_apply, simplicialTransMatrix_self, Matrix.one_mulVec]; rfl
  | succ k ih =>
    rw [simplicialTransMap_apply, simplicialTransMatrix_succ_of_le B.rank B.intMult (Nat.zero_le k),
      ← Matrix.mulVec_mulVec, ← simplicialTransMap_apply, ih, intStageDim_succ]

/-- A Bratteli diagram `B` is *unital* if every initial summand size is at least `1` and every row
of every multiplicity matrix `B.mult k` contains at least one strictly positive entry. -/
def IsUnital (B : BratteliDiagram) : Prop :=
  (∀ j : Fin (B.rank 0), 1 ≤ B.initDim j) ∧
    ∀ (k : ℕ) (i : Fin (B.rank (k + 1))), ∃ j : Fin (B.rank k), 1 ≤ B.mult k i j

/-- Definitional unfolding of `Order.BratteliDiagram.IsUnital`. -/
theorem isUnital_def (B : BratteliDiagram) :
    B.IsUnital = ((∀ j : Fin (B.rank 0), 1 ≤ B.initDim j) ∧
      ∀ (k : ℕ) (i : Fin (B.rank (k + 1))), ∃ j : Fin (B.rank k), 1 ≤ B.mult k i j) := rfl

/-- Characterization of unitality for a Bratteli diagram. -/
@[grind =] theorem isUnital_iff {B : BratteliDiagram} :
    B.IsUnital ↔ (∀ j : Fin (B.rank 0), 1 ≤ B.initDim j) ∧
      ∀ (k : ℕ) (i : Fin (B.rank (k + 1))), ∃ j : Fin (B.rank k), 1 ≤ B.mult k i j := Iff.rfl

/-- A Bratteli diagram `B` is *primitive* (simple-telescope) if for every stage `k : ℕ` there
exists `m > k` whose composite transition matrix `M_{m-1} ⋯ M_k` has all entries at least `1`. -/
def IsPrimitive (B : BratteliDiagram) : Prop :=
  ∀ k : ℕ, ∃ (m : ℕ) (hkm : k < m),
    ∀ i j, 1 ≤ simplicialTransMatrix B.rank B.intMult k m hkm.le i j

/-- Definitional unfolding of `Order.BratteliDiagram.IsPrimitive`. -/
theorem isPrimitive_def (B : BratteliDiagram) :
    B.IsPrimitive = ∀ k : ℕ, ∃ (m : ℕ) (hkm : k < m),
      ∀ (i : Fin (B.rank m)) (j : Fin (B.rank k)),
        1 ≤ simplicialTransMatrix B.rank B.intMult k m hkm.le i j := rfl

/-- Characterization of primitivity for a Bratteli diagram. -/
@[grind =] theorem isPrimitive_iff {B : BratteliDiagram} :
    B.IsPrimitive ↔ ∀ k : ℕ, ∃ (m : ℕ) (hkm : k < m),
      ∀ (i : Fin (B.rank m)) (j : Fin (B.rank k)),
        1 ≤ simplicialTransMatrix B.rank B.intMult k m hkm.le i j := Iff.rfl

/-- Algebraic direct-limit `K_0` group `G_B = lim_k (ℤ^{r(k)}, M_k)` of `B`. -/
abbrev LimitGroup (B : BratteliDiagram) : Type := SimplicialLimitGroup B.rank B.intMult

/-- Inductive positive cone `G_B^+` of `B` inside `B.LimitGroup`. -/
noncomputable abbrev limitCone (B : BratteliDiagram) : AddSubmonoid B.LimitGroup :=
  simplicialLimitCone B.rank B.intMult B.intMult_nonneg

/-- Ordered simplicial dimension group `(G_B, G_B^+)` associated with `B`. -/
abbrev DimensionGroup (B : BratteliDiagram) : Type := WithCone B.limitCone

/-- Canonical monotone stage homomorphism `ι_k : ℤ^{r(k)} →+o B.DimensionGroup`. -/
noncomputable abbrev stageOrderHom (B : BratteliDiagram) (k : ℕ) :
    (Fin (B.rank k) → ℤ) →+o B.DimensionGroup :=
  simplicialOrderHom B.rank B.intMult B.intMult_nonneg k

/-- Canonical distinguished element `u_B = ι_0(d_0)` in `B.DimensionGroup`. -/
noncomputable def orderUnit (B : BratteliDiagram) : B.DimensionGroup :=
  B.stageOrderHom 0 B.intInitDim

/-- Definitional unfolding of `Order.BratteliDiagram.orderUnit`. -/
theorem orderUnit_def (B : BratteliDiagram) : B.orderUnit = B.stageOrderHom 0 B.intInitDim := rfl

/-- For every Bratteli diagram `B`, `B.DimensionGroup` is a dimension group. -/
instance instIsDimensionGroup (B : BratteliDiagram) : IsDimensionGroup B.DimensionGroup :=
  isDimensionGroup_withCone_simplicialLimitCone B.rank B.intMult B.intMult_nonneg

/-- Every propagated stage size coordinate of a unital Bratteli diagram is at least `1`. -/
theorem one_le_stageDim {B : BratteliDiagram} (hB : B.IsUnital) (k : ℕ) (i : Fin (B.rank k)) :
    1 ≤ B.stageDim k i := by
  induction k with
  | zero => exact hB.1 i
  | succ k ih =>
    obtain ⟨j₀, hj₀⟩ := hB.2 k i; rw [stageDim_succ]; simp only [Matrix.mulVec, dotProduct]
    have hterm : 1 ≤ B.mult k i j₀ * B.stageDim k j₀ := Nat.mul_pos hj₀ (ih j₀)
    exact hterm.trans (Finset.single_le_sum
      (f := fun j ↦ B.mult k i j * B.stageDim k j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))

/-- Every integer-cast stage size coordinate of a unital Bratteli diagram is at least `1`. -/
theorem one_le_intStageDim {B : BratteliDiagram} (hB : B.IsUnital) (k : ℕ) (i : Fin (B.rank k)) :
    1 ≤ B.intStageDim k i := by
  rw [intStageDim_apply]; exact Int.ofNat_le.mpr (one_le_stageDim hB k i)

/-- At every stage `k : ℕ`, the canonical stage map sends `B.intStageDim k` to `B.orderUnit`. -/
@[simp] theorem stageOrderHom_intStageDim (B : BratteliDiagram) (k : ℕ) :
    B.stageOrderHom k (B.intStageDim k) = B.orderUnit := by
  apply (WithCone.ofCone B.limitCone).injective
  rw [orderUnit_def, ofCone_simplicialOrderHom_apply, ofCone_simplicialOrderHom_apply,
    ← B.simplicialTransMap_zero_intInitDim k,
    simplicialOf_transMap B.rank B.intMult (Nat.zero_le k) B.intInitDim]

/-- For a unital Bratteli diagram `B`, `B.orderUnit` is an order unit of `B.DimensionGroup`. -/
theorem isOrderUnit_orderUnit {B : BratteliDiagram} (hB : B.IsUnital) :
    IsOrderUnit B.orderUnit := by
  rw [orderUnit_def]
  exact isOrderUnit_simplicialOf_zero_of_step (u := B.intStageDim)
    (fun k i ↦ B.one_le_intStageDim hB k i) (fun k ↦ (B.intStageDim_succ k).symm)

/-- The normalized state space `S(G_B, G_B^+, u_B)` of a unital Bratteli diagram is compact. -/
theorem isCompact_stateSpace_orderUnit {B : BratteliDiagram} (hB : B.IsUnital) :
    IsCompact (stateSpace B.orderUnit) := isCompact_stateSpace (B.isOrderUnit_orderUnit hB)

/-- Canonical bijection between normalized states on `(B.DimensionGroup, B.orderUnit)` and
projective nonnegative weight sequences `SimplicialWeightSeq B.rank B.intMult B.intInitDim`. -/
noncomputable def dimensionStateEquivWeightSeq (B : BratteliDiagram) :
    DimensionState B.orderUnit ≃ SimplicialWeightSeq B.rank B.intMult B.intInitDim :=
  dimensionStateSimplicialEquivWeightSeq B.rank B.intMult B.intMult_nonneg B.intInitDim

/-- Forward evaluation of `B.dimensionStateEquivWeightSeq` at stage `k` and vertex `i`. -/
@[simp] theorem dimensionStateEquivWeightSeq_apply (B : BratteliDiagram)
    (s : DimensionState B.orderUnit) (k : ℕ) (i : Fin (B.rank k)) :
    (B.dimensionStateEquivWeightSeq s).val k i = s.val (B.stageOrderHom k (Pi.single i 1)) := rfl

/-- Inverse evaluation of `B.dimensionStateEquivWeightSeq` on a stage-`k` vector. -/
@[simp] theorem dimensionStateEquivWeightSeq_symm_apply (B : BratteliDiagram)
    (w : SimplicialWeightSeq B.rank B.intMult B.intInitDim) (k : ℕ) (x : Fin (B.rank k) → ℤ) :
    (B.dimensionStateEquivWeightSeq.symm w).val (B.stageOrderHom k x) =
      ∑ i, (x i : ℝ) * w.val k i :=
  dimensionStateSimplicialEquivWeightSeq_symm_apply B.rank B.intMult B.intMult_nonneg
    B.intInitDim w k x

private lemma transMap_pos_of_pos_of_unital {B : BratteliDiagram} (hB : B.IsUnital)
    {m ℓ : ℕ} (hmℓ : m ≤ ℓ) {z : Fin (B.rank m) → ℤ} (hz : ∀ i, 1 ≤ z i) :
    ∀ i : Fin (B.rank ℓ), 1 ≤ simplicialTransMap B.rank B.intMult m ℓ hmℓ z i := by
  induction ℓ with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmℓ; intro i
    rw [simplicialTransMap_apply, simplicialTransMatrix_self, Matrix.one_mulVec]; exact hz i
  | succ t ih =>
    by_cases hmt : m = t + 1
    · subst hmt; intro i
      rw [simplicialTransMap_apply, simplicialTransMatrix_self, Matrix.one_mulVec]; exact hz i
    · have hmt' : m ≤ t := Nat.le_of_lt_succ (lt_of_le_of_ne hmℓ hmt)
      intro i; obtain ⟨j₀, hj₀⟩ := hB.2 t i
      have hj₀_int : (1 : ℤ) ≤ B.intMult t i j₀ := by rw [intMult_apply]; exact Int.ofNat_le.mpr hj₀
      have hprev := ih hmt'
      rw [simplicialTransMap_apply, simplicialTransMatrix_succ_of_le B.rank B.intMult hmt',
        ← Matrix.mulVec_mulVec, ← simplicialTransMap_apply, Matrix.mulVec, dotProduct]
      exact (by have hpj := hprev j₀; nlinarith :
        1 ≤ B.intMult t i j₀ * simplicialTransMap B.rank B.intMult m t hmt' z j₀).trans
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (B.intMult_nonneg t i j)
          (zero_le_one.trans (hprev j))) (Finset.mem_univ j₀))

/-- **Order-Unit Simplicity of Primitive Unital Bratteli Diagrams**: every strictly positive
element `g > 0` (`0 ≤ g ∧ g ≠ 0`) of `B.DimensionGroup` is an order unit. -/
theorem isOrderUnit_of_pos {B : BratteliDiagram} (hU : B.IsUnital) (hP : B.IsPrimitive)
    {g : B.DimensionGroup} (hg : 0 < g) : IsOrderUnit g := by
  obtain ⟨k, x, hx_cone, hxg⟩ :=
    mem_simplicialLimitCone_iff.mp (WithCone.nonneg_iff_mem.mp hg.le)
  have hx_ne : x ≠ 0 := fun hx0 ↦ hg.ne' ((WithCone.ofCone B.limitCone).injective
    (by simpa [hx0] using hxg.symm))
  have hex_j : ∃ j₀ : Fin (B.rank k), 1 ≤ x j₀ := by
    by_contra hnot; push Not at hnot
    exact hx_ne (funext fun j ↦ by
      have h0 := hx_cone j; have h1 := hnot j; change x j = 0; omega)
  obtain ⟨j₀, hj₀⟩ := hex_j; obtain ⟨m, hkm, hTm⟩ := hP k
  set z : Fin (B.rank m) → ℤ := simplicialTransMap B.rank B.intMult k m hkm.le x
  have hz_pos : ∀ i : Fin (B.rank m), 1 ≤ z i := fun i ↦ by
    change 1 ≤ (simplicialTransMatrix B.rank B.intMult k m hkm.le).mulVec x i
    simp only [Matrix.mulVec, dotProduct]
    exact (by have ht := hTm i j₀; nlinarith :
      1 ≤ simplicialTransMatrix B.rank B.intMult k m hkm.le i j₀ * x j₀).trans
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (zero_le_one.trans (hTm i j)) (hx_cone j))
        (Finset.mem_univ j₀))
  refine IsOrderUnit.of_forall_exists_le_nsmul hg.le fun h ↦ ?_
  obtain ⟨k_h, y₀, hy₀⟩ := DirectLimit.exists_eq_mk _ (WithCone.ofCone B.limitCone h)
  have hy₀' : WithCone.ofCone B.limitCone h = simplicialOf B.rank B.intMult k_h y₀ := hy₀
  let ℓ : ℕ := max m k_h
  have hmℓ : m ≤ ℓ := le_max_left m k_h; have hk_hℓ : k_h ≤ ℓ := le_max_right m k_h
  let y : Fin (B.rank ℓ) → ℤ := simplicialTransMap B.rank B.intMult k_h ℓ hk_hℓ y₀
  let w : Fin (B.rank ℓ) → ℤ := simplicialTransMap B.rank B.intMult m ℓ hmℓ z
  have hw_pos : ∀ i : Fin (B.rank ℓ), 1 ≤ w i := B.transMap_pos_of_pos_of_unital hU hmℓ hz_pos
  have hw_of : simplicialOf B.rank B.intMult ℓ w = WithCone.ofCone B.limitCone g :=
    (simplicialOf_transMap B.rank B.intMult hmℓ z).trans
      ((simplicialOf_transMap B.rank B.intMult hkm.le x).trans hxg)
  have hy_of : simplicialOf B.rank B.intMult ℓ y = WithCone.ofCone B.limitCone h :=
    (simplicialOf_transMap B.rank B.intMult hk_hℓ y₀).trans hy₀'.symm
  let N : ℕ := ∑ i : Fin (B.rank ℓ), (y i).natAbs
  refine ⟨N, ?_⟩
  rw [WithCone.le_iff_sub_mem, map_nsmul, ← hw_of, ← hy_of, ← map_nsmul, ← map_sub]
  refine mem_simplicialLimitCone_iff.mpr ⟨ℓ, N • w - y, fun i ↦ ?_, rfl⟩
  have hwi : 1 ≤ w i := hw_pos i
  have hyi_cast : ((y i).natAbs : ℤ) ≤ N := Nat.cast_le.mpr
    (Finset.single_le_sum (f := fun j ↦ (y j).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i))
  have habs : y i ≤ ((y i).natAbs : ℤ) := Int.le_natAbs
  change 0 ≤ (N : ℤ) * w i - y i; nlinarith

/-- Strict positivity of every normalized state on a primitive unital Bratteli diagram. -/
theorem dimensionState_pos_of_pos {B : BratteliDiagram} (hU : B.IsUnital) (hP : B.IsPrimitive)
    (s : DimensionState B.orderUnit) {g : B.DimensionGroup} (hg : 0 < g) : 0 < s.val g := by
  obtain ⟨n, -, hhi⟩ := (B.isOrderUnit_of_pos hU hP hg).exists_neg_nsmul_le_and_le_nsmul
    B.orderUnit
  have h1 : (1 : ℝ) ≤ (n : ℝ) * s.val g := by
    have hm : s.val B.orderUnit ≤ s.val (n • g) := s.val.monotone' hhi
    rwa [s.apply_unit, map_nsmul, nsmul_eq_mul] at hm
  have hsg_nn : 0 ≤ s.val g := s.map_nonneg hg.le
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num at h1
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn); nlinarith
end BratteliDiagram

/-- Concrete stationary `2 × 2` all-ones Bratteli diagram (`r(k) = 2`, `M_k = [[1, 1], [1, 1]]`,
`d_0 = (1, 1)`), modeling a primitive unital dyadic dimension group. -/
def stationaryAllOnesBratteli : BratteliDiagram where
  rank _ := 2; mult _ := Matrix.of fun _ _ ↦ 1; initDim _ := 1

/-- Every stage of `stationaryAllOnesBratteli` has rank `2`. -/
@[simp] theorem stationaryAllOnesBratteli_rank (k : ℕ) :
    stationaryAllOnesBratteli.rank k = 2 := rfl

/-- `Order.stationaryAllOnesBratteli` is unital. -/
theorem isUnital_stationaryAllOnesBratteli : stationaryAllOnesBratteli.IsUnital :=
  ⟨fun _ ↦ le_rfl, fun _ _ ↦ ⟨⟨0, Nat.zero_lt_two⟩, le_rfl⟩⟩

/-- `Order.stationaryAllOnesBratteli` is primitive (all transition entries equal `1` at `k + 1`). -/
theorem isPrimitive_stationaryAllOnesBratteli : stationaryAllOnesBratteli.IsPrimitive := fun k ↦
  ⟨k + 1, Nat.lt_succ_self k, fun _ _ ↦ by rw [simplicialTransMatrix_step]; rfl⟩

/-- `stationaryAllOnesBratteli.DimensionGroup` is nontrivial (`0 ≠ orderUnit`). -/
scoped instance instNontrivialStationaryAllOnesDimensionGroup :
    Nontrivial stationaryAllOnesBratteli.DimensionGroup := by
  refine ⟨⟨0, stationaryAllOnesBratteli.orderUnit, fun h0 ↦ ?_⟩⟩
  let w : SimplicialWeightSeq stationaryAllOnesBratteli.rank stationaryAllOnesBratteli.intMult
      stationaryAllOnesBratteli.intInitDim :=
    ⟨fun k _ ↦ (1 / 2 : ℝ) ^ (k + 1),
      ⟨fun _ _ ↦ by positivity,
       fun k ↦ funext fun _ ↦ by
         change ∑ _ : Fin 2, (((1 : ℕ) : ℤ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1 + 1) = (1 / 2 : ℝ) ^ (k + 1)
         rw [Fin.sum_univ_two, Nat.cast_one, Int.cast_one, one_mul, pow_succ (1 / 2 : ℝ) (k + 1)]
         ring,
       by change ∑ _ : Fin 2, (1 / 2 : ℝ) ^ 1 * (((1 : ℕ) : ℤ) : ℝ) = 1
          rw [Fin.sum_univ_two]; norm_num⟩⟩
  let s := stationaryAllOnesBratteli.dimensionStateEquivWeightSeq.symm w
  have hs0 : s.val 0 = 0 := map_zero s.val
  have hsu : s.val stationaryAllOnesBratteli.orderUnit = 1 := s.apply_unit
  have heq : s.val 0 = s.val stationaryAllOnesBratteli.orderUnit := congrArg s.val h0; linarith

/-- Concrete stationary `2 × 2` diagonal Bratteli diagram (`r(k) = 2`, `M_k = [[2, 0], [0, 2]]`,
`d_0 = (1, 1)`): unital yet non-primitive (two decoupled dyadic ideals). -/
def decoupledDyadicBratteli : BratteliDiagram where
  rank _ := 2; mult _ := Matrix.of fun i j ↦ if i.val = j.val then 2 else 0; initDim _ := 1

/-- Every stage of `decoupledDyadicBratteli` has rank `2`. -/
@[simp] theorem decoupledDyadicBratteli_rank (k : ℕ) : decoupledDyadicBratteli.rank k = 2 := rfl

/-- `Order.decoupledDyadicBratteli` is unital. -/
theorem isUnital_decoupledDyadicBratteli : decoupledDyadicBratteli.IsUnital :=
  ⟨fun _ ↦ le_rfl, fun _ i ↦ ⟨i, by change 1 ≤ if i.val = i.val then 2 else 0; simp⟩⟩

private lemma decoupledDyadic_transMatrix_offDiag {k m : ℕ} (hkm : k ≤ m) :
    simplicialTransMatrix decoupledDyadicBratteli.rank decoupledDyadicBratteli.intMult
      k m hkm ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = 0 := by
  induction m with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hkm; rw [simplicialTransMatrix_self]
    exact Matrix.one_apply_ne fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)
  | succ t ih =>
    by_cases hkt : k = t + 1
    · subst hkt; rw [show hkm = le_rfl from Subsingleton.elim _ _, simplicialTransMatrix_self]
      exact Matrix.one_apply_ne fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)
    · have hkt' : k ≤ t := Nat.le_of_lt_succ (lt_of_le_of_ne hkm hkt)
      rw [show hkm = Nat.le_succ_of_le hkt' from Subsingleton.elim _ _,
        simplicialTransMatrix_succ_of_le decoupledDyadicBratteli.rank
          decoupledDyadicBratteli.intMult hkt', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : c.val = 1
      · have hc1 : c = ⟨1, Nat.one_lt_two⟩ := Fin.ext hc; rw [hc1, ih hkt', mul_zero]
      · have hm0 : decoupledDyadicBratteli.intMult t ⟨1, Nat.one_lt_two⟩ c = 0 := by
          change ((if (1 : ℕ) = c.val then (2 : ℕ) else 0 : ℕ) : ℤ) = 0; simp [Ne.symm hc]
        rw [hm0, zero_mul]

/-- `Order.decoupledDyadicBratteli` is NOT primitive. -/
theorem not_isPrimitive_decoupledDyadicBratteli : ¬ decoupledDyadicBratteli.IsPrimitive := by
  intro hP; obtain ⟨m, h0m, hm⟩ := hP 0
  have h10 := hm ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩
  rw [decoupledDyadic_transMatrix_offDiag h0m.le] at h10; omega

private noncomputable def decoupledCoordWeightSeq (idx : ℕ) (hidx : idx = 0 ∨ idx = 1) :
    SimplicialWeightSeq decoupledDyadicBratteli.rank decoupledDyadicBratteli.intMult
      decoupledDyadicBratteli.intInitDim :=
  ⟨fun k i ↦ if i.val = idx then (1 / 2 : ℝ) ^ k else 0,
    ⟨fun _ i ↦ by by_cases hi : i.val = idx <;> simp [hi],
     fun k ↦ funext fun i ↦ by
       change ∑ j : Fin 2, (((if j.val = i.val then (2 : ℕ) else 0 : ℕ) : ℤ) : ℝ) *
         (if j.val = idx then (1 / 2 : ℝ) ^ (k + 1) else 0) =
           if i.val = idx then (1 / 2 : ℝ) ^ k else 0
       rw [Fin.sum_univ_two]
       have h2pow : (2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by rw [pow_succ]; ring
       rcases hidx with rfl | rfl <;> fin_cases i
       · simpa [Fin.val_zero, Fin.val_one] using h2pow
       · norm_num
       · norm_num
       · simpa [Fin.val_zero, Fin.val_one] using h2pow,
     by change ∑ j : Fin 2, (if j.val = idx then (1 / 2 : ℝ) ^ 0 else 0) * (((1 : ℕ) : ℤ) : ℝ) = 1
        rw [Fin.sum_univ_two]; rcases hidx with rfl | rfl <;> norm_num⟩⟩

/-- `decoupledDyadicBratteli.DimensionGroup` is nontrivial. -/
scoped instance instNontrivialDecoupledDyadicDimensionGroup :
    Nontrivial decoupledDyadicBratteli.DimensionGroup := by
  refine ⟨⟨0, decoupledDyadicBratteli.orderUnit, fun h0 ↦ ?_⟩⟩
  let s := decoupledDyadicBratteli.dimensionStateEquivWeightSeq.symm
    (decoupledCoordWeightSeq 0 (Or.inl rfl))
  have hs0 : s.val 0 = 0 := map_zero s.val
  have hsu : s.val decoupledDyadicBratteli.orderUnit = 1 := s.apply_unit
  have heq : s.val 0 = s.val decoupledDyadicBratteli.orderUnit := congrArg s.val h0; linarith

/-- Non-tautology witness for `Order.BratteliDiagram.isOrderUnit_of_pos`: in the unital
non-primitive diagram `decoupledDyadicBratteli`, the stage-`0` first basis generator `ι_0(1, 0)` is
strictly positive yet is NOT an order unit. -/
theorem pos_and_not_isOrderUnit_decoupledDyadicBratteli :
    0 < decoupledDyadicBratteli.stageOrderHom 0
        (Pi.single (⟨0, Nat.zero_lt_two⟩ : Fin (decoupledDyadicBratteli.rank 0)) 1) ∧
      ¬ IsOrderUnit (decoupledDyadicBratteli.stageOrderHom 0
        (Pi.single (⟨0, Nat.zero_lt_two⟩ : Fin (decoupledDyadicBratteli.rank 0)) 1)) := by
  let s₁ := decoupledDyadicBratteli.dimensionStateEquivWeightSeq.symm
    (decoupledCoordWeightSeq 0 (Or.inl rfl))
  let s₂ := decoupledDyadicBratteli.dimensionStateEquivWeightSeq.symm
    (decoupledCoordWeightSeq 1 (Or.inr rfl))
  let v₀ : Fin (decoupledDyadicBratteli.rank 0) → ℤ :=
    Pi.single (⟨0, Nat.zero_lt_two⟩ : Fin (decoupledDyadicBratteli.rank 0)) 1
  let e₀ := decoupledDyadicBratteli.stageOrderHom 0 v₀
  have hv00 : v₀ ⟨0, Nat.zero_lt_two⟩ = 1 := Pi.single_eq_same _ 1
  have hv01 : v₀ ⟨1, Nat.one_lt_two⟩ = 0 := Pi.single_eq_of_ne (by decide) 1
  have hs_eval : ∀ (idx : ℕ) (hidx : idx = 0 ∨ idx = 1),
      (decoupledDyadicBratteli.dimensionStateEquivWeightSeq.symm
        (decoupledCoordWeightSeq idx hidx)).val e₀ = if 0 = idx then 1 else 0 := fun idx hidx ↦ by
    rw [decoupledDyadicBratteli.dimensionStateEquivWeightSeq_symm_apply _ 0 v₀]
    change ∑ x : Fin 2, (v₀ x : ℝ) * (if x.val = idx then (1 / 2 : ℝ) ^ 0 else 0) = _
    rw [Fin.sum_univ_two]
    change (v₀ ⟨0, Nat.zero_lt_two⟩ : ℝ) * (if (0 : ℕ) = idx then (1 / 2 : ℝ) ^ 0 else 0) +
      (v₀ ⟨1, Nat.one_lt_two⟩ : ℝ) * (if (1 : ℕ) = idx then (1 / 2 : ℝ) ^ 0 else 0) = _
    rw [hv00, hv01]; rcases hidx with rfl | rfl <;> norm_num
  have hs₁_e₀ : s₁.val e₀ = 1 := by simpa using hs_eval 0 (Or.inl rfl)
  have hs₂_e₀ : s₂.val e₀ = 0 := by simpa using hs_eval 1 (Or.inr rfl)
  refine ⟨lt_of_le_of_ne ?_ ?_, fun hu ↦ ?_⟩
  · have hnn : (0 : Fin 2 → ℤ) ≤ Pi.single (0 : Fin 2) 1 := fun i ↦ by fin_cases i <;> decide
    have hm : decoupledDyadicBratteli.stageOrderHom 0 0 ≤ e₀ :=
      (decoupledDyadicBratteli.stageOrderHom 0).monotone' hnn
    rwa [map_zero] at hm
  · intro h0; have heq : s₁.val 0 = s₁.val e₀ := congrArg s₁.val h0
    rw [map_zero, hs₁_e₀] at heq; norm_num at heq
  · obtain ⟨n, -, hhi⟩ := hu.exists_neg_nsmul_le_and_le_nsmul decoupledDyadicBratteli.orderUnit
    have hm : s₂.val decoupledDyadicBratteli.orderUnit ≤ s₂.val (n • e₀) := s₂.val.monotone' hhi
    rw [s₂.apply_unit, map_nsmul, hs₂_e₀, smul_zero] at hm; linarith

end Order

