module

public import PaperLib.Algebra.Tropical.RationalFunction.Basic
public import PaperLib.Analysis.MetricGraph.PiecewiseAffine
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Separation.Hausdorff

/-!
# Congruence Varieties and the Tropical Zariski Topology

Congruence varieties of ring congruences on the semifield of tropical rational functions
`Tropical.RatFunc σ`, their Galois connection with vanishing congruences, semifield
characterizations of proper congruences, the twisted-product congruence realizing finite unions,
tropical bump functions identifying the tropical Zariski topology on `Fin n → ℝ` with the
Euclidean topology, global Lipschitz regularity, and univariate piecewise integral-affinity.

## Main declarations

* `Tropical.RatFunc.congruenceVariety`, `Tropical.RatFunc.vanishingCon`,
  `Tropical.RatFunc.subset_congruenceVariety_iff_le_vanishingCon`,
  `Tropical.RatFunc.isClosed_congruenceVariety`
* `Tropical.RatFunc.toSubsemiring`,
  `Tropical.RatFunc.quotientSemifield`, `Tropical.RatFunc.subsemiringSemifield`,
  `Tropical.RatFunc.tfae_congruence_semifield`,
  `Tropical.RatFunc.congruenceVariety_eq_empty_of_rel_mul_const`,
  `Tropical.RatFunc.quotientEvalReal`, `Tropical.RatFunc.quotient_semifield_over_trop_of_nonempty`,
  `Tropical.RatFunc.congruenceVariety_eq_empty_of_not_semifield_over_trop`
* `Tropical.RatFunc.twistedProd`, `Tropical.RatFunc.twistedCon`,
  `Tropical.RatFunc.congruenceVariety_bot`, `Tropical.RatFunc.congruenceVariety_top`,
  `Tropical.RatFunc.congruenceVariety_iSup`, `Tropical.RatFunc.congruenceVariety_twistedCon`
* `Tropical.RatFunc.tropDistNeg`, `Tropical.RatFunc.tropBump`,
  `Tropical.RatFunc.evalToReal_tropDistNeg_eq_neg_dist`,
  `Tropical.RatFunc.evalToReal_tropBump_eq_max`,
  `Tropical.RatFunc.congruenceVariety_vanishingCon_of_isClosed`,
  `Tropical.RatFunc.isClosed_iff_exists_congruenceVariety`,
  `Tropical.RatFunc.tropicalZariskiTopology`,
  `Tropical.RatFunc.tropicalZariskiTopology_eq_euclidean`
* `Tropical.RatFunc.exists_lipschitzWith_evalToReal`,
  `Tropical.RatFunc.isPiecewiseAffineOnIcc_evalToReal_fin_one`

## References

* JuAe Song, *Congruences on tropical rational function semifields and tropical curves*,
  arXiv:2305.04204 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Tropical.RatFunc

private abbrev TropReal : Type := MaxTropical (WithBot ℝ)

/-! ### Private tropical arithmetic helpers -/

private lemma trop_coe_ne_zero (r : ℝ) : MaxTropical.trop (r : WithBot ℝ) ≠ 0 := by
  intro h
  have := congrArg MaxTropical.untrop h
  simp at this

private lemma maxTropical_add_eq_zero_iff {a b : TropReal} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← MaxTropical.untrop_inj_iff]
  change max (MaxTropical.untrop a) (MaxTropical.untrop b) = ⊥ ↔ _
  simp only [max_eq_bot, ← MaxTropical.untrop_inj_iff, MaxTropical.untrop_zero]

private lemma add_ne_zero_of_ne_zero {σ : Type*} {f g : RatFunc σ} (hf : f ≠ 0) : f + g ≠ 0 := by
  intro h0
  have hx := congrArg (evalReal (fun _ ↦ 0)) h0
  rw [map_add, map_zero, maxTropical_add_eq_zero_iff] at hx
  exact evalReal_ne_zero_of_ne_zero hf (fun _ ↦ 0) hx.1

private lemma maxTropical_trop_coe_pow (r : ℝ) (k : ℕ) :
    (MaxTropical.trop (r : WithBot ℝ)) ^ k = MaxTropical.trop (((k : ℝ) * r : ℝ) : WithBot ℝ) := by
  induction k with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; rfl
  | succ k ih =>
    rw [pow_succ, ih]
    refine MaxTropical.untrop_injective ?_
    simp only [MaxTropical.untrop_mul, MaxTropical.untrop_trop, ← WithBot.coe_add, Nat.cast_succ]
    congr 1; ring

private lemma maxTropical_monomial_trop_coe {σ : Type*} (x : σ → ℝ) (m : σ →₀ ℕ) :
    ∏ i ∈ m.support, (MaxTropical.trop (x i : WithBot ℝ)) ^ (m i) =
      MaxTropical.trop ((∑ i ∈ m.support, (m i : ℝ) * x i : ℝ) : WithBot ℝ) := by
  classical
  suffices ∀ s : Finset σ, ∏ i ∈ s, (MaxTropical.trop (x i : WithBot ℝ)) ^ (m i) =
      MaxTropical.trop ((∑ i ∈ s, (m i : ℝ) * x i : ℝ) : WithBot ℝ) from this m.support
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, maxTropical_trop_coe_pow, ih]
    exact MaxTropical.untrop_injective
      (by simp only [MaxTropical.untrop_mul, MaxTropical.untrop_trop, ← WithBot.coe_add])

private lemma maxTropical_finset_sum_trop_coe {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) : ∑ i ∈ s, MaxTropical.trop (f i : WithBot ℝ) =
      MaxTropical.trop ((s.sup' hs f : ℝ) : WithBot ℝ) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, ih, Finset.sup'_cons (H := hs)]
    exact MaxTropical.untrop_injective
      (by simp only [MaxTropical.untrop_add, MaxTropical.untrop_trop, ← WithBot.coe_max])

private lemma evalToReal_ofPolyFunc_mk {σ : Type*} {p : MvPolynomial σ TropReal} (hp : p ≠ 0)
    (x : σ → ℝ) :
    evalToReal (ofPolyFunc σ (polyFuncMk σ p)) x =
      p.support.sup' (MvPolynomial.support_nonempty.mpr hp) fun m ↦
        (MaxTropical.untrop (p.coeff m)).unbotD 0 + ∑ i ∈ m.support, (m i : ℝ) * x i := by
  have hsup : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  have hterm : ∀ m ∈ p.support,
      p.coeff m * ∏ i ∈ m.support, (MaxTropical.trop (x i : WithBot ℝ)) ^ (m i) =
        MaxTropical.trop ((((MaxTropical.untrop (p.coeff m)).unbotD 0 +
          ∑ i ∈ m.support, (m i : ℝ) * x i : ℝ)) : WithBot ℝ) := fun m hm ↦ by
    rw [maxTropical_monomial_trop_coe]
    cases hc : MaxTropical.untrop (p.coeff m) with
    | bot => exact absurd (MaxTropical.untrop_injective hc) (MvPolynomial.mem_support_iff.mp hm)
    | coe c =>
      exact MaxTropical.untrop_injective
        (by simp only [MaxTropical.untrop_mul, MaxTropical.untrop_trop, hc, WithBot.unbotD_coe,
          ← WithBot.coe_add])
  rw [evalToReal_def, evalReal_ofPolyFunc, PolyFunc.evalReal_mk, MvPolynomial.eval_eq,
    Finset.sum_congr rfl hterm, maxTropical_finset_sum_trop_coe hsup, MaxTropical.untrop_trop,
    WithBot.unbotD_coe]

private lemma evalReal_eq_iff_evalToReal_eq {σ : Type*} {f g : RatFunc σ} (hf : f ≠ 0)
    (hg : g ≠ 0) (x : σ → ℝ) : evalReal x f = evalReal x g ↔ evalToReal f x = evalToReal g x := by
  constructor
  · intro h
    have h' : MaxTropical.trop (evalToReal f x : WithBot ℝ) =
        MaxTropical.trop (evalToReal g x : WithBot ℝ) :=
      (trop_evalToReal_of_ne_zero hf x).trans (h.trans (trop_evalToReal_of_ne_zero hg x).symm)
    exact WithBot.coe_injective (MaxTropical.trop_injective h')
  · intro h
    rw [← trop_evalToReal_of_ne_zero hf x, ← trop_evalToReal_of_ne_zero hg x, h]

/-! ### 1. Congruence varieties and vanishing congruences -/

section Varieties

variable {σ : Type*}

/-- The congruence variety `V(E) ⊆ (σ → ℝ)` cut out by a ring congruence `E` on
`Tropical.RatFunc σ`: the set of real points at which every `E`-equivalent pair agrees. -/
def congruenceVariety (E : RingCon (RatFunc σ)) : Set (σ → ℝ) :=
  {x | ∀ ⦃f g : RatFunc σ⦄, E f g → evalReal x f = evalReal x g}

/-- Definitional unfolding of `Tropical.RatFunc.congruenceVariety`. -/
theorem congruenceVariety_def (E : RingCon (RatFunc σ)) :
    congruenceVariety E = {x | ∀ ⦃f g : RatFunc σ⦄, E f g → evalReal x f = evalReal x g} := by
  rfl

/-- Membership characterization for `Tropical.RatFunc.congruenceVariety`. -/
@[simp, grind =]
theorem mem_congruenceVariety_iff {E : RingCon (RatFunc σ)} {x : σ → ℝ} :
    x ∈ congruenceVariety E ↔ ∀ ⦃f g : RatFunc σ⦄, E f g → evalReal x f = evalReal x g := by
  rfl

/-- The vanishing congruence `E(V)` on `Tropical.RatFunc σ` associated to `V ⊆ (σ → ℝ)`:
two tropical rational functions are equivalent iff their evaluations agree at every point of `V`. -/
def vanishingCon (V : Set (σ → ℝ)) : RingCon (RatFunc σ) where
  r f g := ∀ x ∈ V, evalReal x f = evalReal x g
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h x hx ↦ (h x hx).symm,
    fun h₁ h₂ x hx ↦ (h₁ x hx).trans (h₂ x hx)⟩
  add' h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]
  mul' h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]

/-- Relation characterization for `Tropical.RatFunc.vanishingCon`. -/
@[simp, grind =]
theorem vanishingCon_apply (V : Set (σ → ℝ)) (f g : RatFunc σ) :
    vanishingCon V f g ↔ ∀ x ∈ V, evalReal x f = evalReal x g := by
  rfl

/-- Antitone Galois connection between subsets of `σ → ℝ` and congruences on `RatFunc σ`:
`V ⊆ congruenceVariety E ↔ E ≤ vanishingCon V`. -/
theorem subset_congruenceVariety_iff_le_vanishingCon {V : Set (σ → ℝ)}
    {E : RingCon (RatFunc σ)} : V ⊆ congruenceVariety E ↔ E ≤ vanishingCon V :=
  ⟨fun h _ _ hfg _ hx ↦ h hx hfg, fun h x hx _ _ hfg ↦ h hfg x hx⟩

/-- Enlarging a congruence shrinks its congruence variety. -/
theorem congruenceVariety_anti {E F : RingCon (RatFunc σ)} (h : E ≤ F) :
    congruenceVariety F ⊆ congruenceVariety E :=
  fun _ hx _ _ hfg ↦ hx (h hfg)

/-- Enlarging a subset refines (decreases) its vanishing congruence. -/
theorem vanishingCon_anti {U V : Set (σ → ℝ)} (h : U ⊆ V) :
    vanishingCon V ≤ vanishingCon U :=
  fun _ _ hfg x hx ↦ hfg x (h hx)

/-- Every subset is contained in the congruence variety of its vanishing congruence. -/
theorem subset_congruenceVariety_vanishingCon (V : Set (σ → ℝ)) :
    V ⊆ congruenceVariety (vanishingCon V) :=
  subset_congruenceVariety_iff_le_vanishingCon.mpr le_rfl

/-- Every congruence refines the vanishing congruence of its congruence variety. -/
theorem le_vanishingCon_congruenceVariety (E : RingCon (RatFunc σ)) :
    E ≤ vanishingCon (congruenceVariety E) :=
  subset_congruenceVariety_iff_le_vanishingCon.mp subset_rfl

/-- Idempotence of the vanishing congruence closure: `E(V(E(V))) = E(V)`. -/
theorem vanishingCon_congruenceVariety_vanishingCon (V : Set (σ → ℝ)) :
    vanishingCon (congruenceVariety (vanishingCon V)) = vanishingCon V :=
  le_antisymm (vanishingCon_anti (subset_congruenceVariety_vanishingCon V))
    (le_vanishingCon_congruenceVariety (vanishingCon V))

/-- Idempotence of the congruence variety closure: `V(E(V(E))) = V(E)`. -/
theorem congruenceVariety_vanishingCon_congruenceVariety (E : RingCon (RatFunc σ)) :
    congruenceVariety (vanishingCon (congruenceVariety E)) = congruenceVariety E :=
  Set.Subset.antisymm (congruenceVariety_anti (le_vanishingCon_congruenceVariety E))
    (subset_congruenceVariety_vanishingCon (congruenceVariety E))

/-- Every congruence variety `congruenceVariety E` is closed in the product topology on `σ → ℝ`. -/
theorem isClosed_congruenceVariety (E : RingCon (RatFunc σ)) :
    IsClosed (congruenceVariety E) := by
  have heq : congruenceVariety E =
      ⋂ p : {p : RatFunc σ × RatFunc σ // E p.1 p.2},
        {x : σ → ℝ | evalReal x p.val.1 = evalReal x p.val.2} := by
    ext x
    simp only [mem_congruenceVariety_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall,
      Prod.forall]
  rw [heq]
  refine isClosed_iInter fun ⟨⟨f, g⟩, _⟩ ↦ ?_
  by_cases hf : f = 0
  · by_cases hg : g = 0
    · subst hf; subst hg; simp
    · have hemp : {x : σ → ℝ | evalReal x f = evalReal x g} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hf, map_zero]
        exact (evalReal_ne_zero_of_ne_zero hg x).symm
      rw [hemp]; exact isClosed_empty
  · by_cases hg : g = 0
    · have hemp : {x : σ → ℝ | evalReal x f = evalReal x g} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hg, map_zero]
        exact evalReal_ne_zero_of_ne_zero hf x
      rw [hemp]; exact isClosed_empty
    · have hset : {x : σ → ℝ | evalReal x f = evalReal x g} =
          {x : σ → ℝ | evalToReal f x = evalToReal g x} := by
        ext x; exact evalReal_eq_iff_evalToReal_eq hf hg x
      rw [hset]
      exact isClosed_eq (continuous_evalToReal hf) (continuous_evalToReal hg)

end Varieties

/-! ### 2. Semifield characterizations for congruences on `RatFunc σ` -/

section SemifieldCharacterization

variable {σ : Type*}

/-- View a ring congruence `E` on `RatFunc σ` as a subsemiring of `RatFunc σ × RatFunc σ`
with carrier `{(f, g) | E f g}`. -/
def toSubsemiring (E : RingCon (RatFunc σ)) : Subsemiring (RatFunc σ × RatFunc σ) where
  carrier := {p | E p.1 p.2}
  mul_mem' h₁ h₂ := E.mul h₁ h₂
  one_mem' := E.refl 1
  add_mem' h₁ h₂ := E.add h₁ h₂
  zero_mem' := E.refl 0

/-- Membership characterization for `Tropical.RatFunc.toSubsemiring`. -/
@[simp, grind =]
theorem mem_toSubsemiring_iff (E : RingCon (RatFunc σ)) (p : RatFunc σ × RatFunc σ) :
    p ∈ toSubsemiring E ↔ E p.1 p.2 := by
  rfl

private lemma inv_rel_of_rel {E : RingCon (RatFunc σ)} {f g : RatFunc σ} (hfg : E f g)
    (hf : f ≠ 0) (hg : g ≠ 0) : E f⁻¹ g⁻¹ := by
  have h1 : E (f * (f⁻¹ * g⁻¹)) (g * (f⁻¹ * g⁻¹)) := E.mul hfg (E.refl (f⁻¹ * g⁻¹))
  have h2 : f * (f⁻¹ * g⁻¹) = g⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul]
  have h3 : g * (f⁻¹ * g⁻¹) = f⁻¹ := by rw [mul_comm f⁻¹ g⁻¹, ← mul_assoc, mul_inv_cancel₀ hg,
    one_mul]
  rw [h2, h3] at h1
  exact E.symm h1

/-- When no nonzero rational function is congruent to `0` modulo `E`, the quotient `E.Quotient`
carries a canonical `Semifield` structure extending its quotient `CommSemiring` structure. -/
@[instance_reducible]
noncomputable def quotientSemifield {E : RingCon (RatFunc σ)}
    (h : ∀ f : RatFunc σ, E f 0 → f = 0) : Semifield E.Quotient := by
  classical
  exact
    { inv := fun a ↦ Quotient.liftOn' a (fun f : RatFunc σ ↦ ((f⁻¹ : RatFunc σ) : E.Quotient))
        fun f g hfg ↦ by
          change E f g at hfg
          by_cases hf : f = 0
          · have hg : g = 0 := h g (E.symm (hf ▸ hfg))
            subst hf; subst hg; rfl
          · have hg : g ≠ 0 := fun hg0 ↦ hf (h f (hg0 ▸ hfg))
            exact Quotient.sound' (inv_rel_of_rel hfg hf hg)
      exists_pair_ne := ⟨0, 1, fun h01 ↦ one_ne_zero (h 1 (E.symm (Quotient.exact' h01)))⟩
      inv_zero := by
        change (((0 : RatFunc σ)⁻¹ : RatFunc σ) : E.Quotient) = 0
        rw [inv_zero]; rfl
      mul_inv_cancel := fun a ha ↦ by
        induction a using Quotient.inductionOn with
        | h f =>
          have hf : f ≠ 0 := fun hf0 ↦ ha (by subst hf0; rfl)
          change ((f * f⁻¹ : RatFunc σ) : E.Quotient) = 1
          rw [mul_inv_cancel₀ hf]; rfl
      nnqsmul := _ }

/-- When no nonzero rational function is congruent to `0` modulo `E`, the subsemiring
`toSubsemiring E ⊆ RatFunc σ × RatFunc σ` carries a canonical `Semifield` structure. -/
@[instance_reducible]
noncomputable def subsemiringSemifield {E : RingCon (RatFunc σ)}
    (h : ∀ f : RatFunc σ, E f 0 → f = 0) : Semifield (toSubsemiring E) := by
  classical
  exact
    { inv := fun a ↦
        if ha : a = 0 then 0
        else ⟨(a.val.1⁻¹, a.val.2⁻¹), by
          have hf : a.val.1 ≠ 0 := fun hf0 ↦ ha <| Subtype.ext <| Prod.ext hf0 <|
            h a.val.2 (E.symm (hf0 ▸ a.property))
          have hg : a.val.2 ≠ 0 := fun hg0 ↦ ha <| Subtype.ext <| Prod.ext
            (h a.val.1 (hg0 ▸ a.property)) hg0
          exact inv_rel_of_rel a.property hf hg⟩
      exists_pair_ne := ⟨0, 1, fun h01 ↦
        zero_ne_one (α := RatFunc σ) (congrArg (fun p : toSubsemiring E ↦ p.val.1) h01)⟩
      inv_zero := by simp
      mul_inv_cancel := fun a ha ↦ by
        simp only [ha, ↓reduceDIte]
        have hf : a.val.1 ≠ 0 := fun hf0 ↦ ha <| Subtype.ext <| Prod.ext hf0 <|
          h a.val.2 (E.symm (hf0 ▸ a.property))
        have hg : a.val.2 ≠ 0 := fun hg0 ↦ ha <| Subtype.ext <| Prod.ext
          (h a.val.1 (hg0 ▸ a.property)) hg0
        exact Subtype.ext <| Prod.ext (mul_inv_cancel₀ hf) (mul_inv_cancel₀ hg)
      nnqsmul := _ }

/-- Semifield characterization for a ring congruence `E` on `Tropical.RatFunc σ`:
the following are equivalent:
1. Only `0` is congruent to `0` modulo `E`.
2. `E.Quotient` is a semifield (`IsField E.Quotient`).
3. `toSubsemiring E ⊆ RatFunc σ × RatFunc σ` is a semifield (`IsField (toSubsemiring E)`). -/
theorem tfae_congruence_semifield (E : RingCon (RatFunc σ)) :
    List.TFAE
      [∀ f : RatFunc σ, E f 0 → f = 0,
       IsField E.Quotient,
       IsField (toSubsemiring E)] := by
  tfae_have 1 → 2 := fun h ↦ by
    let _ : Semifield E.Quotient := quotientSemifield h
    exact Semifield.toIsField E.Quotient
  tfae_have 2 → 1 := fun h f hf ↦ by
    have : Nontrivial E.Quotient := h.nontrivial
    by_contra hf0
    have h10 : E 1 0 := by
      have hmul := E.mul hf (E.refl f⁻¹)
      rwa [mul_inv_cancel₀ hf0, zero_mul] at hmul
    exact zero_ne_one (α := E.Quotient) (Quotient.sound' (E.symm h10))
  tfae_have 1 → 3 := fun h ↦ by
    let _ : Semifield (toSubsemiring E) := subsemiringSemifield h
    exact Semifield.toIsField (toSubsemiring E)
  tfae_have 3 → 1 := fun h f hf ↦ by
    by_contra hf0
    have ha : (⟨(f, 0), hf⟩ : toSubsemiring E) ≠ 0 := fun h0 ↦
      hf0 (congrArg (fun p : toSubsemiring E ↦ p.val.1) h0)
    obtain ⟨b, hmul⟩ := h.mul_inv_cancel ha
    have h01 := congrArg (fun p : toSubsemiring E ↦ p.val.2) hmul
    simp only [Subsemiring.coe_mul, Prod.snd_mul, zero_mul, OneMemClass.coe_one,
      Prod.snd_one] at h01
    exact zero_ne_one h01
  tfae_finish

/-- For any ring congruence `E` on `Tropical.RatFunc σ`, `E.Quotient` admits a `Semifield`
structure if and only if it satisfies `IsField E.Quotient`. -/
theorem nonempty_semifield_quotient_iff (E : RingCon (RatFunc σ)) :
    Nonempty (Semifield E.Quotient) ↔ IsField E.Quotient := by
  constructor
  · rintro ⟨sf⟩
    have hnt : Nontrivial E.Quotient := sf.toNontrivial
    have hzero : ∀ f : RatFunc σ, E f 0 → f = 0 := fun f hf ↦ by
      by_contra hf0
      have h10 : E 1 0 := by
        have hmul := E.mul hf (E.refl f⁻¹)
        rwa [mul_inv_cancel₀ hf0, zero_mul] at hmul
      exact zero_ne_one (α := E.Quotient) (Quotient.sound' (E.symm h10))
    exact ((tfae_congruence_semifield E).out 1 2).mp hzero
  · intro h
    exact ⟨quotientSemifield (((tfae_congruence_semifield E).out 2 1).mp h)⟩

/-- If a nonzero rational function `f` is congruent to `f * C σ t` for some `t ≠ 1`, then the
congruence variety `congruenceVariety E` is empty. -/
theorem congruenceVariety_eq_empty_of_rel_mul_const {E : RingCon (RatFunc σ)}
    (h : ∃ f : RatFunc σ, f ≠ 0 ∧ ∃ t : MaxTropical (WithBot ℝ), t ≠ 1 ∧ E f (f * C σ t)) :
    congruenceVariety E = ∅ := by
  obtain ⟨f, hf, t, ht, hrel⟩ := h
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hev := hx hrel
  rw [map_mul, evalReal_C] at hev
  have h1 : evalReal x f * 1 = evalReal x f * t := by rw [mul_one]; exact hev
  exact ht (mul_left_cancel₀ (evalReal_ne_zero_of_ne_zero hf x) h1).symm

/-- Real evaluation at a point `x ∈ congruenceVariety E` factored through `E.Quotient` as a
`MaxTropical (WithBot ℝ)`-algebra homomorphism. -/
noncomputable def quotientEvalReal {E : RingCon (RatFunc σ)} {x : σ → ℝ}
    (hx : x ∈ congruenceVariety E) :
    E.Quotient →ₐ[MaxTropical (WithBot ℝ)] MaxTropical (WithBot ℝ) :=
  E.liftₐ (evalReal x) fun _ _ hfg ↦ hx hfg

/-- Evaluating `quotientEvalReal hx` on the quotient class of `f` recovers `evalReal x f`. -/
@[simp, grind =]
theorem quotientEvalReal_mk {E : RingCon (RatFunc σ)} {x : σ → ℝ}
    (hx : x ∈ congruenceVariety E) (f : RatFunc σ) :
    quotientEvalReal hx (f : E.Quotient) = evalReal x f :=
  E.liftₐ_mk (evalReal x) (fun _ _ hfg ↦ hx hfg) f

/-- If `congruenceVariety E` is nonempty, then `E.Quotient` is a semifield containing
`MaxTropical (WithBot ℝ)` injectively via `algebraMap`, and only `0` is `E`-equivalent to `0`. -/
theorem quotient_semifield_over_trop_of_nonempty {E : RingCon (RatFunc σ)}
    (hne : (congruenceVariety E).Nonempty) :
    (∀ f : RatFunc σ, E f 0 → f = 0) ∧
      IsField E.Quotient ∧
      Function.Injective (algebraMap (MaxTropical (WithBot ℝ)) E.Quotient) := by
  obtain ⟨x, hx⟩ := hne
  have hzero : ∀ f : RatFunc σ, E f 0 → f = 0 := fun f hf ↦ by
    by_contra hf0
    exact evalReal_ne_zero_of_ne_zero hf0 x (by simpa using hx hf)
  have hsf : IsField E.Quotient :=
    ((tfae_congruence_semifield E).out 1 2).mp hzero
  have hinj : Function.Injective (algebraMap (MaxTropical (WithBot ℝ)) E.Quotient) :=
    Function.LeftInverse.injective (AlgHom.commutes (quotientEvalReal hx))
  exact ⟨hzero, hsf, hinj⟩

/-- If `E.Quotient` fails to be a semifield admitting an injective `algebraMap` from
`MaxTropical (WithBot ℝ)`, then `congruenceVariety E` is empty. -/
theorem congruenceVariety_eq_empty_of_not_semifield_over_trop {E : RingCon (RatFunc σ)}
    (h : ¬ (IsField E.Quotient ∧
      Function.Injective (algebraMap (MaxTropical (WithBot ℝ)) E.Quotient))) :
    congruenceVariety E = ∅ := by
  by_contra hne
  have hnonempty : (congruenceVariety E).Nonempty := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨_, hsf, hinj⟩ := quotient_semifield_over_trop_of_nonempty hnonempty
  exact h ⟨hsf, hinj⟩

end SemifieldCharacterization

/-! ### 3. Twisted product and Zariski closed-set axioms -/

section TwistedProduct

variable {σ : Type*}

/-- The twisted product of two pairs `(f₁, f₂)` and `(g₁, g₂)` in `RatFunc σ × RatFunc σ`:
`(f₁ * g₁ + f₂ * g₂, f₁ * g₂ + f₂ * g₁)`. -/
noncomputable def twistedProd (p q : RatFunc σ × RatFunc σ) : RatFunc σ × RatFunc σ :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- Definitional unfolding of `Tropical.RatFunc.twistedProd`. -/
theorem twistedProd_def (p q : RatFunc σ × RatFunc σ) :
    twistedProd p q = (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1) := by
  rfl

/-- The twisted product congruence `twistedCon E F` generated by all twisted products of pairs in
`E` and `F`. -/
noncomputable def twistedCon (E F : RingCon (RatFunc σ)) : RingCon (RatFunc σ) :=
  ringConGen fun a b ↦
    ∃ f₁ f₂ g₁ g₂, E f₁ f₂ ∧ F g₁ g₂ ∧ (a, b) = twistedProd (f₁, f₂) (g₁, g₂)

/-- Definitional unfolding of `Tropical.RatFunc.twistedCon`. -/
theorem twistedCon_def (E F : RingCon (RatFunc σ)) :
    twistedCon E F = ringConGen (fun a b ↦
      ∃ f₁ f₂ g₁ g₂, E f₁ f₂ ∧ F g₁ g₂ ∧ (a, b) = twistedProd (f₁, f₂) (g₁, g₂)) := by
  rfl

/-- The congruence variety of the discrete congruence `⊥` is the whole space `σ → ℝ`. -/
theorem congruenceVariety_bot : congruenceVariety (⊥ : RingCon (RatFunc σ)) = Set.univ := by
  ext x
  simp only [mem_congruenceVariety_iff, Set.mem_univ, iff_true]
  intro f g hfg
  have heq : f = g := hfg
  rw [heq]

/-- The congruence variety of the total congruence `⊤` is empty. -/
theorem congruenceVariety_top : congruenceVariety (⊤ : RingCon (RatFunc σ)) = ∅ := by
  ext x
  simp only [mem_congruenceVariety_iff, Set.mem_empty_iff_false, iff_false]
  intro hx
  have h01 : evalReal x (0 : RatFunc σ) = evalReal x (1 : RatFunc σ) := hx trivial
  simp only [map_zero, map_one] at h01
  exact zero_ne_one h01

/-- The congruence variety of an arbitrary supremum of congruences is the intersection of their
congruence varieties. -/
theorem congruenceVariety_iSup {ι : Type*} (E : ι → RingCon (RatFunc σ)) :
    congruenceVariety (⨆ i, E i) = ⋂ i, congruenceVariety (E i) := by
  ext x
  rw [Set.mem_iInter]
  simp only [← Set.singleton_subset_iff,
    subset_congruenceVariety_iff_le_vanishingCon, iSup_le_iff]

private lemma withBot_twisted_lt {a₁ a₂ b₁ b₂ : WithBot ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂) :
    max (a₁ + b₂) (a₂ + b₁) < max (a₁ + b₁) (a₂ + b₂) := by
  cases ha2 : a₂ with
  | bot => exact absurd (ha2 ▸ ha) not_lt_bot
  | coe r₂ =>
    cases hb2 : b₂ with
    | bot => exact absurd (hb2 ▸ hb) not_lt_bot
    | coe s₂ =>
      have h1 : a₁ + (s₂ : WithBot ℝ) < (r₂ : WithBot ℝ) + (s₂ : WithBot ℝ) := by
        cases ha1 : a₁ with
        | bot =>
          simp only [WithBot.bot_add, ← WithBot.coe_add]
          exact WithBot.bot_lt_coe _
        | coe r₁ =>
          rw [ha1, ha2, WithBot.coe_lt_coe] at ha
          simp only [← WithBot.coe_add, WithBot.coe_lt_coe]
          linarith
      have h2 : (r₂ : WithBot ℝ) + b₁ < (r₂ : WithBot ℝ) + (s₂ : WithBot ℝ) := by
        cases hb1 : b₁ with
        | bot =>
          simp only [WithBot.add_bot, ← WithBot.coe_add]
          exact WithBot.bot_lt_coe _
        | coe s₁ =>
          rw [hb1, hb2, WithBot.coe_lt_coe] at hb
          simp only [← WithBot.coe_add, WithBot.coe_lt_coe]
          linarith
      exact (max_lt h1 h2).trans_le (le_max_right _ _)

private lemma tropReal_twisted_ne {a₁ a₂ b₁ b₂ : TropReal} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    a₁ * b₁ + a₂ * b₂ ≠ a₁ * b₂ + a₂ * b₁ := by
  intro heq
  have h' : max (MaxTropical.untrop a₁ + MaxTropical.untrop b₁)
      (MaxTropical.untrop a₂ + MaxTropical.untrop b₂) =
      max (MaxTropical.untrop a₁ + MaxTropical.untrop b₂)
        (MaxTropical.untrop a₂ + MaxTropical.untrop b₁) := by
    simpa [MaxTropical.untrop_add, MaxTropical.untrop_mul] using congrArg MaxTropical.untrop heq
  have ha' : MaxTropical.untrop a₁ ≠ MaxTropical.untrop a₂ :=
    fun h ↦ ha (MaxTropical.untrop_injective h)
  have hb' : MaxTropical.untrop b₁ ≠ MaxTropical.untrop b₂ :=
    fun h ↦ hb (MaxTropical.untrop_injective h)
  rcases lt_or_gt_of_ne ha' with ha_lt | ha_gt <;> rcases lt_or_gt_of_ne hb' with hb_lt | hb_gt
  · exact (withBot_twisted_lt ha_lt hb_lt).ne' h'
  · exact (withBot_twisted_lt ha_lt hb_gt).ne h'
  · have hlt := withBot_twisted_lt ha_gt hb_lt
    rw [max_comm (MaxTropical.untrop a₂ + MaxTropical.untrop b₂),
      max_comm (MaxTropical.untrop a₂ + MaxTropical.untrop b₁)] at hlt
    exact hlt.ne h'
  · have hlt := withBot_twisted_lt ha_gt hb_gt
    rw [max_comm (MaxTropical.untrop a₂ + MaxTropical.untrop b₁),
      max_comm (MaxTropical.untrop a₂ + MaxTropical.untrop b₂)] at hlt
    exact hlt.ne' h'

/-- The congruence variety of the twisted product congruence `twistedCon E F` is the union of the
congruence varieties of `E` and `F`. -/
theorem congruenceVariety_twistedCon (E F : RingCon (RatFunc σ)) :
    congruenceVariety (twistedCon E F) = congruenceVariety E ∪ congruenceVariety F := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨hE, hF⟩ := hnot
    simp only [mem_congruenceVariety_iff, not_forall] at hE hF
    obtain ⟨f₁, f₂, hfrel, hfne⟩ := hE
    obtain ⟨g₁, g₂, hgrel, hgne⟩ := hF
    have hgen : twistedCon E F (f₁ * g₁ + f₂ * g₂) (f₁ * g₂ + f₂ * g₁) :=
      RingConGen.Rel.of _ _ ⟨f₁, f₂, g₁, g₂, hfrel, hgrel, rfl⟩
    have hev := hx hgen
    simp only [map_add, map_mul] at hev
    exact tropReal_twisted_ne hfne hgne hev
  · rw [subset_congruenceVariety_iff_le_vanishingCon, twistedCon_def, RingCon.ringConGen_le]
    rintro a b ⟨f₁, f₂, g₁, g₂, hfrel, hgrel, hab⟩ x hx
    rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
    rcases hx with hxE | hxF
    · simp only [map_add, map_mul, hxE hfrel, add_comm]
    · simp only [map_add, map_mul, hxF hgrel]

end TwistedProduct

/-! ### 4. Tropical bump function and the tropical Zariski topology on `Fin n → ℝ` -/

section TropicalZariski

/-- Tropical rational function evaluating on `Fin n → ℝ` to `-dist x a = -max_i |x i - a i|`.
Defined as `1` when `n = 0`, and as `(∑ i, (C (-a i) * X i + (C (-a i) * X i)⁻¹))⁻¹` for
`n > 0`. -/
noncomputable def tropDistNeg {n : ℕ} (a : Fin n → ℝ) : RatFunc (Fin n) :=
  if n = 0 then 1
  else
    (∑ i : Fin n,
      (C (Fin n) (MaxTropical.trop ((-a i : ℝ) : WithBot ℝ)) * X i +
        (C (Fin n) (MaxTropical.trop ((-a i : ℝ) : WithBot ℝ)) * X i)⁻¹))⁻¹

/-- Tropical bump function around `a : Fin n → ℝ` of radius `ε : ℝ`, evaluating to
`max (-dist x a) (-ε)`. -/
noncomputable def tropBump {n : ℕ} (a : Fin n → ℝ) (ε : ℝ) : RatFunc (Fin n) :=
  tropDistNeg a + C (Fin n) (MaxTropical.trop ((-ε : ℝ) : WithBot ℝ))

/-- Definitional unfolding of `Tropical.RatFunc.tropBump`. -/
theorem tropBump_def {n : ℕ} (a : Fin n → ℝ) (ε : ℝ) :
    tropBump a ε = tropDistNeg a + C (Fin n) (MaxTropical.trop ((-ε : ℝ) : WithBot ℝ)) := by
  rfl

private lemma tropDistNeg_term_evalReal {n : ℕ} (a x : Fin n → ℝ) (i : Fin n) :
    evalReal x (C (Fin n) (MaxTropical.trop ((-a i : ℝ) : WithBot ℝ)) * X i +
        (C (Fin n) (MaxTropical.trop ((-a i : ℝ) : WithBot ℝ)) * X i)⁻¹) =
      MaxTropical.trop ((|x i - a i| : ℝ) : WithBot ℝ) := by
  have hprod : evalReal x (C (Fin n) (MaxTropical.trop ((-a i : ℝ) : WithBot ℝ)) * X i) =
      MaxTropical.trop ((x i - a i : ℝ) : WithBot ℝ) := by
    rw [map_mul, evalReal_C, evalReal_X]
    exact MaxTropical.untrop_injective (by
      simp only [MaxTropical.untrop_mul, MaxTropical.untrop_trop, ← WithBot.coe_add]
      congr 1; ring)
  rw [map_add, evalReal_inv, hprod, MaxTropical.inv_trop_coe]
  exact MaxTropical.untrop_injective (by
    simp only [MaxTropical.untrop_add, MaxTropical.untrop_trop, ← WithBot.coe_max]
    rfl)

private lemma evalReal_tropDistNeg {n : ℕ} (a x : Fin n → ℝ) :
    evalReal x (tropDistNeg a) = MaxTropical.trop ((-dist x a : ℝ) : WithBot ℝ) := by
  unfold tropDistNeg
  split_ifs with hn
  · subst hn
    have hxa : x = a := Subsingleton.elim x a
    rw [hxa, dist_self, neg_zero, map_one]
    rfl
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    rw [evalReal_inv, map_sum,
      Finset.sum_congr rfl (fun i _ ↦ tropDistNeg_term_evalReal a x i),
      maxTropical_finset_sum_trop_coe hne, MaxTropical.inv_trop_coe]
    have hsup : Finset.univ.sup' hne (fun i : Fin n ↦ |x i - a i|) = dist x a := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le hne _ fun i _ ↦ by
          simpa [Real.dist_eq] using dist_le_pi_dist x a i
      · rw [dist_pi_le_iff (le_trans (abs_nonneg _)
            (Finset.le_sup' (fun i : Fin n ↦ |x i - a i|)
              (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩)))]
        intro i
        simpa [Real.dist_eq] using Finset.le_sup' (fun j : Fin n ↦ |x j - a j|) (Finset.mem_univ i)
    rw [hsup]

/-- `tropDistNeg a` is always a nonzero tropical rational function. -/
theorem tropDistNeg_ne_zero {n : ℕ} (a : Fin n → ℝ) : tropDistNeg a ≠ 0 := by
  intro h0
  have hev := congrArg (evalReal a) h0
  rw [evalReal_tropDistNeg, map_zero] at hev
  exact trop_coe_ne_zero (-dist a a) hev

/-- `tropBump a ε` is always a nonzero tropical rational function. -/
theorem tropBump_ne_zero {n : ℕ} (a : Fin n → ℝ) (ε : ℝ) : tropBump a ε ≠ 0 :=
  add_ne_zero_of_ne_zero (tropDistNeg_ne_zero a)

/-- Real evaluation of `tropDistNeg a` equals `-dist x a` in the `ℓ∞` metric on `Fin n → ℝ`. -/
theorem evalToReal_tropDistNeg_eq_neg_dist {n : ℕ} (a x : Fin n → ℝ) :
    evalToReal (tropDistNeg a) x = -dist x a := by
  rw [evalToReal_def, evalReal_tropDistNeg, MaxTropical.untrop_trop, WithBot.unbotD_coe]

/-- Real evaluation of `tropDistNeg a` at the center `a` equals `0`. -/
theorem evalToReal_tropDistNeg_self {n : ℕ} (a : Fin n → ℝ) :
    evalToReal (tropDistNeg a) a = 0 := by
  rw [evalToReal_tropDistNeg_eq_neg_dist, dist_self, neg_zero]

/-- Real evaluation of `tropBump a ε` at `x` equals `max (-dist x a) (-ε)`. -/
theorem evalToReal_tropBump_eq_max {n : ℕ} (a : Fin n → ℝ) (ε : ℝ) (x : Fin n → ℝ) :
    evalToReal (tropBump a ε) x = max (-dist x a) (-ε) := by
  have hc : C (Fin n) (MaxTropical.trop ((-ε : ℝ) : WithBot ℝ)) ≠ 0 := fun h0 ↦
    trop_coe_ne_zero (-ε) (by simpa using congrArg (evalReal a) h0)
  rw [tropBump_def, evalToReal_add_of_ne_zero (tropDistNeg_ne_zero a) hc,
    evalToReal_tropDistNeg_eq_neg_dist, evalToReal_C_trop]

/-- For `0 < ε`, the tropical bump function `tropBump a ε` evaluates to `0` at `a`. -/
theorem evalToReal_tropBump_self_of_pos {n : ℕ} (a : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    evalToReal (tropBump a ε) a = 0 := by
  rw [evalToReal_tropBump_eq_max, dist_self, neg_zero, max_eq_left (by linarith)]

/-- Outside the open `ε`-ball around `a` (i.e. when `ε ≤ dist x a`), `tropBump a ε` evaluates
constantly to `-ε`. -/
theorem evalToReal_tropBump_eq_neg_of_dist_ge {n : ℕ} (a : Fin n → ℝ) {ε : ℝ} {x : Fin n → ℝ}
    (h : ε ≤ dist x a) : evalToReal (tropBump a ε) x = -ε := by
  rw [evalToReal_tropBump_eq_max, max_eq_right (neg_le_neg h)]

/-- Every Euclidean-closed subset `S ⊆ (Fin n → ℝ)` is recovered as the congruence variety of its
vanishing congruence: `congruenceVariety (vanishingCon S) = S`. -/
theorem congruenceVariety_vanishingCon_of_isClosed {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsClosed S) : congruenceVariety (vanishingCon S) = S := by
  refine Set.Subset.antisymm (fun a ha ↦ ?_) (subset_congruenceVariety_vanishingCon S)
  by_contra haS
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl a haS
  let c : RatFunc (Fin n) := C (Fin n) (MaxTropical.trop ((-ε : ℝ) : WithBot ℝ))
  have hc : c ≠ 0 := fun h0 ↦
    trop_coe_ne_zero (-ε) (by simpa [c] using congrArg (evalReal a) h0)
  have hrel : vanishingCon S (tropBump a ε) c := fun x hxS ↦ by
    have hdist : ε ≤ dist x a := by
      by_contra hlt
      exact hball (not_le.mp hlt) hxS
    exact (evalReal_eq_iff_evalToReal_eq (tropBump_ne_zero a ε) hc x).mpr (by
      rw [evalToReal_tropBump_eq_neg_of_dist_ge a hdist, evalToReal_C_trop])
  have heq := (evalReal_eq_iff_evalToReal_eq (tropBump_ne_zero a ε) hc a).mp (ha hrel)
  rw [evalToReal_tropBump_self_of_pos a hεpos, evalToReal_C_trop] at heq
  linarith

/-- A subset of `Fin n → ℝ` is Euclidean-closed if and only if it is the congruence variety of
some ring congruence on `Tropical.RatFunc (Fin n)`. -/
theorem isClosed_iff_exists_congruenceVariety {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsClosed S ↔ ∃ E : RingCon (RatFunc (Fin n)), congruenceVariety E = S :=
  ⟨fun hS ↦ ⟨vanishingCon S, congruenceVariety_vanishingCon_of_isClosed hS⟩,
    fun ⟨E, hE⟩ ↦ hE ▸ isClosed_congruenceVariety E⟩

/-- The tropical Zariski topology on `Fin n → ℝ`, whose closed sets are precisely the congruence
varieties `congruenceVariety E` of ring congruences on `Tropical.RatFunc (Fin n)`. -/
@[instance_reducible]
def tropicalZariskiTopology (n : ℕ) : TopologicalSpace (Fin n → ℝ) :=
  TopologicalSpace.ofClosed
    {S : Set (Fin n → ℝ) | ∃ E : RingCon (RatFunc (Fin n)), congruenceVariety E = S}
    ⟨⊤, congruenceVariety_top⟩
    (fun A hA ↦ by
      classical
      choose E hE using fun S : A ↦ hA S.property
      refine ⟨⨆ S : A, E S, ?_⟩
      rw [congruenceVariety_iSup]
      ext x
      simp only [Set.mem_iInter, Set.mem_sInter, Subtype.forall]
      exact ⟨fun h S hS ↦ by
          have hS' : congruenceVariety (E ⟨S, hS⟩) = S := hE ⟨S, hS⟩
          rw [← hS']; exact h S hS,
        fun h S hS ↦ by
          have hS' : congruenceVariety (E ⟨S, hS⟩) = S := hE ⟨S, hS⟩
          rw [hS']; exact h S hS⟩)
    (fun A ⟨EA, hEA⟩ B ⟨EB, hEB⟩ ↦
      ⟨twistedCon EA EB, by rw [congruenceVariety_twistedCon, hEA, hEB]⟩)

/-- Characterization of closed sets in `tropicalZariskiTopology n`. -/
@[simp]
theorem isClosed_tropicalZariskiTopology_iff {n : ℕ} (S : Set (Fin n → ℝ)) :
    @IsClosed (Fin n → ℝ) (tropicalZariskiTopology n) S ↔
      ∃ E : RingCon (RatFunc (Fin n)), congruenceVariety E = S := by
  have h : @IsClosed (Fin n → ℝ) (tropicalZariskiTopology n) S ↔
      Sᶜᶜ ∈ {T : Set (Fin n → ℝ) | ∃ E : RingCon (RatFunc (Fin n)), congruenceVariety E = T} :=
    ⟨fun hc ↦ hc.isOpen_compl, fun ho ↦ @IsClosed.mk _ (tropicalZariskiTopology n) S ho⟩
  rw [h, compl_compl]
  rfl

/-- The tropical Zariski topology on `Fin n → ℝ` coincides with the standard Euclidean topology. -/
theorem tropicalZariskiTopology_eq_euclidean (n : ℕ) :
    tropicalZariskiTopology n = (inferInstance : TopologicalSpace (Fin n → ℝ)) := by
  rw [TopologicalSpace.ext_iff]
  intro U
  change Uᶜ ∈ {T : Set (Fin n → ℝ) | ∃ E : RingCon (RatFunc (Fin n)), congruenceVariety E = T} ↔
    IsOpen U
  rw [← isClosed_compl_iff, isClosed_iff_exists_congruenceVariety]
  rfl

end TropicalZariski

/-! ### 5. Lipschitzness and univariate piecewise integral-affinity of `RatFunc` -/

section Regularity

private lemma lipschitzWith_max {α : Type*} [PseudoMetricSpace α] {K₁ K₂ : NNReal}
    {f g : α → ℝ} (hf : LipschitzWith K₁ f) (hg : LipschitzWith K₂ g) :
    LipschitzWith (max K₁ K₂) (fun x ↦ max (f x) (g x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  refine (abs_max_sub_max_le_max (f x) (g x) (f y) (g y)).trans ?_
  rw [max_le_iff]
  have h1 := hf.dist_le_mul x y
  have h2 := hg.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K₁ K₂) dist_nonneg
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right K₁ K₂) dist_nonneg

private lemma lipschitzWith_finset_sup' {α ι : Type*} [PseudoMetricSpace α] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ∃ K : NNReal, LipschitzWith K (f i)) :
    ∃ K : NNReal, LipschitzWith K (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    obtain ⟨Ka, hKa⟩ := hf a (Finset.mem_cons_self a s)
    obtain ⟨Ks, hKs⟩ := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    refine ⟨max Ka Ks, ?_⟩
    simpa only [Finset.sup'_cons (H := hs)] using lipschitzWith_max hKa hKs

private lemma lipschitzWith_monomial {n : ℕ} (c : ℝ) (m : Fin n →₀ ℕ) :
    LipschitzWith (∑ i ∈ m.support, (m i : NNReal))
      (fun x : Fin n → ℝ ↦ c + ∑ i ∈ m.support, (m i : ℝ) * x i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  have hsub : (c + ∑ i ∈ m.support, (m i : ℝ) * x i) - (c + ∑ i ∈ m.support, (m i : ℝ) * y i) =
      ∑ i ∈ m.support, (m i : ℝ) * (x i - y i) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsub]
  calc |∑ i ∈ m.support, (m i : ℝ) * (x i - y i)|
      ≤ ∑ i ∈ m.support, |(m i : ℝ) * (x i - y i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ m.support, (m i : ℝ) * |x i - y i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ i ∈ m.support, (m i : ℝ) * dist x y :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [Real.dist_eq] using dist_le_pi_dist x y i) (Nat.cast_nonneg _)
    _ = (↑(∑ i ∈ m.support, (m i : NNReal)) : ℝ) * dist x y := by
        rw [← Finset.sum_mul, NNReal.coe_sum]
        simp only [NNReal.coe_natCast]

private lemma exists_lipschitzWith_evalToReal_ofPolyFunc {n : ℕ} {a : PolyFunc (Fin n)}
    (ha : a ≠ 0) : ∃ K : NNReal, LipschitzWith K (evalToReal (ofPolyFunc (Fin n) a)) := by
  obtain ⟨p, rfl⟩ := polyFuncMk_surjective (Fin n) a
  have hp : p ≠ 0 := fun hp0 ↦ ha (by rw [hp0, map_zero])
  have heq : evalToReal (ofPolyFunc (Fin n) (polyFuncMk (Fin n) p)) =
      fun x : Fin n → ℝ ↦ p.support.sup' (MvPolynomial.support_nonempty.mpr hp) fun m ↦
        (MaxTropical.untrop (p.coeff m)).unbotD 0 + ∑ i ∈ m.support, (m i : ℝ) * x i :=
    funext fun x ↦ evalToReal_ofPolyFunc_mk hp x
  rw [heq]
  exact lipschitzWith_finset_sup' (MvPolynomial.support_nonempty.mpr hp) _ fun m _ ↦
    ⟨∑ i ∈ m.support, (m i : NNReal),
      lipschitzWith_monomial ((MaxTropical.untrop (p.coeff m)).unbotD 0) m⟩

/-- Every nonzero tropical rational function in `n` variables induces a globally Lipschitz
real-valued function on `Fin n → ℝ`. -/
theorem exists_lipschitzWith_evalToReal {n : ℕ} {f : RatFunc (Fin n)} (hf : f ≠ 0) :
    ∃ K : NNReal, LipschitzWith K (evalToReal f) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_div_ne_zero hf
  obtain ⟨Ka, hKa⟩ := exists_lipschitzWith_evalToReal_ofPolyFunc ha
  obtain ⟨Kb, hKb⟩ := exists_lipschitzWith_evalToReal_ofPolyFunc hb
  refine ⟨Ka + Kb, ?_⟩
  have heq : evalToReal (ofPolyFunc (Fin n) a / ofPolyFunc (Fin n) b) =
      fun x ↦ evalToReal (ofPolyFunc (Fin n) a) x - evalToReal (ofPolyFunc (Fin n) b) x :=
    funext fun x ↦ evalToReal_div_of_ne_zero (mt ofPolyFunc_eq_zero_iff.mp ha)
      (mt ofPolyFunc_eq_zero_iff.mp hb) x
  rw [heq]
  exact hKa.sub hKb

private def IsPWAIntOnIcc (a b : ℝ) (g : ℝ → ℝ) : Prop :=
  MetricGraph.IsPiecewiseAffineOnIcc a b g ∧
    ∀ t ∈ Set.Ico a b, MetricGraph.rightSlopeOnIcc a b g t ∈ Set.range ((↑) : ℤ → ℝ)

private lemma isPWAIntOnIcc_affine (a b : ℝ) (m : ℤ) (c : ℝ) :
    IsPWAIntOnIcc a b (fun t ↦ (m : ℝ) * t + c) :=
  ⟨MetricGraph.isPiecewiseAffineOnIcc_affine a b (m : ℝ) c, fun _ ht ↦
    ⟨m, (MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht.1 ht.2
      (fun _ _ ↦ rfl)).symm⟩⟩

private lemma isPWAIntOnIcc_sub {a b : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsPWAIntOnIcc a b g₁) (h₂ : IsPWAIntOnIcc a b g₂) :
    IsPWAIntOnIcc a b (fun t ↦ g₁ t - g₂ t) := by
  refine ⟨h₁.1.sub h₂.1, fun t ht ↦ ?_⟩
  obtain ⟨m₁, hm₁⟩ := h₁.2 t ht
  obtain ⟨m₂, hm₂⟩ := h₂.2 t ht
  refine ⟨m₁ - m₂, ?_⟩
  have hcongr : MetricGraph.rightSlopeOnIcc a b (fun s ↦ g₁ s - g₂ s) t =
      MetricGraph.rightSlopeOnIcc a b (fun s ↦ g₁ s + (-1) * g₂ s) t :=
    MetricGraph.rightSlopeOnIcc_congr (h₁.1.add (h₂.1.smul (-1)))
      (fun s _ ↦ by ring) ht.1 ht.2
  rw [hcongr, MetricGraph.rightSlopeOnIcc_add h₁.1 (h₂.1.smul (-1)) ht.1 ht.2,
    MetricGraph.rightSlopeOnIcc_smul (-1) h₂.1 ht.1 ht.2, ← hm₁, ← hm₂]
  push_cast; ring

private lemma rightSlopeOnIcc_max_mem {a b t : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : MetricGraph.IsPiecewiseAffineOnIcc a b g₁)
    (hg₂ : MetricGraph.IsPiecewiseAffineOnIcc a b g₂)
    (ha : a ≤ t) (hb : t < b) :
    MetricGraph.rightSlopeOnIcc a b (fun s ↦ max (g₁ s) (g₂ s)) t =
        MetricGraph.rightSlopeOnIcc a b g₁ t ∨
      MetricGraph.rightSlopeOnIcc a b (fun s ↦ max (g₁ s) (g₂ s)) t =
        MetricGraph.rightSlopeOnIcc a b g₂ t := by
  obtain ⟨ε₁, hε₁, hfa₁⟩ := hg₁.exists_right_affine ha hb
  obtain ⟨ε₂, hε₂, hfa₂⟩ := hg₂.exists_right_affine ha hb
  set m₁ := MetricGraph.rightSlopeOnIcc a b g₁ t
  set m₂ := MetricGraph.rightSlopeOnIcc a b g₂ t
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have h1 : ∀ s ∈ Set.Icc t (min b (t + ε)), g₁ s = g₁ t + m₁ * (s - t) := fun s hs ↦
    hfa₁ s ⟨hs.1, hs.2.trans (min_le_min_left b (by linarith [min_le_left ε₁ ε₂]))⟩
  have h2 : ∀ s ∈ Set.Icc t (min b (t + ε)), g₂ s = g₂ t + m₂ * (s - t) := fun s hs ↦
    hfa₂ s ⟨hs.1, hs.2.trans (min_le_min_left b (by linarith [min_le_right ε₁ ε₂]))⟩
  rcases lt_trichotomy (g₁ t) (g₂ t) with hlt | heq | hgt
  · right
    let δ := min ε ((g₂ t - g₁ t) / (|m₁ - m₂| + 1))
    have hden : 0 < |m₁ - m₂| + 1 := by positivity
    have hδ : 0 < δ := lt_min hε (div_pos (sub_pos.mpr hlt) hden)
    exact MetricGraph.rightSlopeOnIcc_eq_of_affine ha hb hδ fun s hs ↦ by
      have hsε : s ∈ Set.Icc t (min b (t + ε)) :=
        ⟨hs.1, hs.2.trans (min_le_min_left b
          (by linarith [min_le_left ε ((g₂ t - g₁ t) / (|m₁ - m₂| + 1))]))⟩
      have hst : s - t ≤ (g₂ t - g₁ t) / (|m₁ - m₂| + 1) := by
        have := hs.2.trans (min_le_right _ _)
        linarith [min_le_right ε ((g₂ t - g₁ t) / (|m₁ - m₂| + 1))]
      have hdiff : (m₁ - m₂) * (s - t) ≤ g₂ t - g₁ t := by
        calc (m₁ - m₂) * (s - t)
            ≤ |m₁ - m₂| * (s - t) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr hs.1)
          _ ≤ (|m₁ - m₂| + 1) * (s - t) :=
              mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hs.1)
          _ ≤ (|m₁ - m₂| + 1) * ((g₂ t - g₁ t) / (|m₁ - m₂| + 1)) :=
              mul_le_mul_of_nonneg_left hst hden.le
          _ = g₂ t - g₁ t := mul_div_cancel₀ _ hden.ne'
      have hle : g₁ s ≤ g₂ s := by rw [h1 s hsε, h2 s hsε]; linarith
      rw [max_eq_right hle, max_eq_right hlt.le, h2 s hsε]
  · rcases le_total m₁ m₂ with hm | hm
    · right
      exact MetricGraph.rightSlopeOnIcc_eq_of_affine ha hb hε fun s hs ↦ by
        have hle : g₁ s ≤ g₂ s := by
          rw [h1 s hs, h2 s hs, heq]
          linarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hs.1)]
        rw [max_eq_right hle, max_eq_right heq.le, h2 s hs]
    · left
      exact MetricGraph.rightSlopeOnIcc_eq_of_affine ha hb hε fun s hs ↦ by
        have hle : g₂ s ≤ g₁ s := by
          rw [h1 s hs, h2 s hs, heq]
          linarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hs.1)]
        rw [max_eq_left hle, max_eq_left heq.ge, h1 s hs]
  · left
    let δ := min ε ((g₁ t - g₂ t) / (|m₂ - m₁| + 1))
    have hden : 0 < |m₂ - m₁| + 1 := by positivity
    have hδ : 0 < δ := lt_min hε (div_pos (sub_pos.mpr hgt) hden)
    exact MetricGraph.rightSlopeOnIcc_eq_of_affine ha hb hδ fun s hs ↦ by
      have hsε : s ∈ Set.Icc t (min b (t + ε)) :=
        ⟨hs.1, hs.2.trans (min_le_min_left b
          (by linarith [min_le_left ε ((g₁ t - g₂ t) / (|m₂ - m₁| + 1))]))⟩
      have hst : s - t ≤ (g₁ t - g₂ t) / (|m₂ - m₁| + 1) := by
        have := hs.2.trans (min_le_right _ _)
        linarith [min_le_right ε ((g₁ t - g₂ t) / (|m₂ - m₁| + 1))]
      have hdiff : (m₂ - m₁) * (s - t) ≤ g₁ t - g₂ t := by
        calc (m₂ - m₁) * (s - t)
            ≤ |m₂ - m₁| * (s - t) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr hs.1)
          _ ≤ (|m₂ - m₁| + 1) * (s - t) :=
              mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hs.1)
          _ ≤ (|m₂ - m₁| + 1) * ((g₁ t - g₂ t) / (|m₂ - m₁| + 1)) :=
              mul_le_mul_of_nonneg_left hst hden.le
          _ = g₁ t - g₂ t := mul_div_cancel₀ _ hden.ne'
      have hle : g₂ s ≤ g₁ s := by rw [h1 s hsε, h2 s hsε]; linarith
      rw [max_eq_left hle, max_eq_left hgt.le, h1 s hsε]

private lemma isPWAIntOnIcc_max {a b : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsPWAIntOnIcc a b g₁) (h₂ : IsPWAIntOnIcc a b g₂) :
    IsPWAIntOnIcc a b (fun t ↦ max (g₁ t) (g₂ t)) :=
  ⟨h₁.1.max h₂.1, fun t ht ↦ by
    rcases rightSlopeOnIcc_max_mem h₁.1 h₂.1 ht.1 ht.2 with h | h
    · rw [h]; exact h₁.2 t ht
    · rw [h]; exact h₂.2 t ht⟩

private lemma isPWAIntOnIcc_finset_sup' {ι : Type*} {a b : ℝ} {s : Finset ι} (hs : s.Nonempty)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, IsPWAIntOnIcc a b (g i)) :
    IsPWAIntOnIcc a b (fun t ↦ s.sup' hs fun i ↦ g i t) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hg i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    simpa only [Finset.sup'_cons (H := hs)] using
      isPWAIntOnIcc_max (hg i (Finset.mem_cons_self i s))
        (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private lemma isPWAIntOnIcc_ofPolyFunc_fin_one {p : PolyFunc (Fin 1)} (hp : p ≠ 0) (a b : ℝ) :
    IsPWAIntOnIcc a b (fun t ↦ evalToReal (ofPolyFunc (Fin 1) p) (fun _ ↦ t)) := by
  obtain ⟨q, rfl⟩ := polyFuncMk_surjective (Fin 1) p
  have hq : q ≠ 0 := fun hq0 ↦ hp (by rw [hq0, map_zero])
  have heq : (fun t : ℝ ↦ evalToReal (ofPolyFunc (Fin 1) (polyFuncMk (Fin 1) q)) (fun _ ↦ t)) =
      fun t ↦ q.support.sup' (MvPolynomial.support_nonempty.mpr hq) fun m ↦
        ((m 0 : ℤ) : ℝ) * t + (MaxTropical.untrop (q.coeff m)).unbotD 0 := by
    funext t
    rw [evalToReal_ofPolyFunc_mk hq]
    refine Finset.sup'_congr (MvPolynomial.support_nonempty.mpr hq) rfl fun m _ ↦ ?_
    have hsum : ∑ i ∈ m.support, (m i : ℝ) * t = (m 0 : ℝ) * t := by
      by_cases h0 : (0 : Fin 1) ∈ m.support
      · have hs : m.support = {0} := by
          ext i; simp [Fin.eq_zero i, h0]
        rw [hs, Finset.sum_singleton]
      · have hs : m.support = ∅ := by
          ext i; simp [Fin.eq_zero i, h0]
        have hm0 : m 0 = 0 := by simpa [Finsupp.mem_support_iff] using h0
        rw [hs, Finset.sum_empty, hm0, Nat.cast_zero, zero_mul]
    rw [hsum, Int.cast_natCast, add_comm]
  rw [heq]
  exact isPWAIntOnIcc_finset_sup' (MvPolynomial.support_nonempty.mpr hq) _ fun m _ ↦
    isPWAIntOnIcc_affine a b (m 0 : ℤ) ((MaxTropical.untrop (q.coeff m)).unbotD 0)

/-- Every nonzero univariate tropical rational function restricts on any closed interval `[a, b]`
to a piecewise-affine function whose right slopes at all points of `[a, b)` are integers. -/
theorem isPiecewiseAffineOnIcc_evalToReal_fin_one {f : RatFunc (Fin 1)} (hf : f ≠ 0) (a b : ℝ) :
    MetricGraph.IsPiecewiseAffineOnIcc a b (fun t ↦ evalToReal f (fun _ ↦ t)) ∧
      ∀ t ∈ Set.Ico a b,
        MetricGraph.rightSlopeOnIcc a b (fun s ↦ evalToReal f (fun _ ↦ s)) t ∈
          Set.range ((↑) : ℤ → ℝ) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := exists_eq_div_ne_zero hf
  have heq : (fun t : ℝ ↦ evalToReal (ofPolyFunc (Fin 1) p / ofPolyFunc (Fin 1) q) (fun _ ↦ t)) =
      fun t ↦ evalToReal (ofPolyFunc (Fin 1) p) (fun _ ↦ t) -
        evalToReal (ofPolyFunc (Fin 1) q) (fun _ ↦ t) :=
    funext fun t ↦ evalToReal_div_of_ne_zero (mt ofPolyFunc_eq_zero_iff.mp hp)
      (mt ofPolyFunc_eq_zero_iff.mp hq) (fun _ ↦ t)
  rw [heq]
  exact isPWAIntOnIcc_sub (isPWAIntOnIcc_ofPolyFunc_fin_one hp a b)
    (isPWAIntOnIcc_ofPolyFunc_fin_one hq a b)

end Regularity

end Tropical.RatFunc
