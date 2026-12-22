module

public import PaperLib.ModelTheory.Geometric.Predimension.SelfSufficient

import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Zilber Exponential Predimension, Schanuel Closures, and Free Exponential Witnesses

This module develops Zilber's exponential predimension on finitely generated $\mathbb{Q}$-subspaces
of characteristic-zero fields equipped with an additive character $E : F \to F$, Schanuel's
inequality and its induced self-sufficient hull closure operator, and concrete negative and
positive separation witnesses:

- The generated exponential field `AddChar.expField` ($\mathbb{Q}(A, E(A))$), its monotonicity,
  compositum identity (`AddChar.expField_sup`), intersection inclusion (`AddChar.expField_inf_le`),
  and transcendence-degree finiteness bound (`AddChar.trdeg_expField_le`,
  `AddChar.trdeg_expField_lt_aleph0`).
- Natural-number exponential transcendence degree (`AddChar.expTrdegNat`), its submodularity
  (`AddChar.expTrdegNat_sup_add_inf_le`), Zilber's exponential predimension
  (`AddChar.zilberPredim`), and its submodularity (`AddChar.isSubmodular_zilberPredim`).
- Schanuel's inequality predicate (`AddChar.IsSchanuelExp`) and the canonical Zilber--Schanuel
  self-sufficient closure operator (`AddChar.schanuelClosure`).
- Concrete separation witnesses: failure of Schanuel's inequality and $\bot$-self-sufficiency for
  the trivial character on $\mathbb{Q}$ (`AddChar.not_isSchanuelExp_one_rat`,
  `AddChar.not_isSelfSufficient_zilberPredim_one_bot`,
  `AddChar.isSelfSufficient_zilberPredim_one_top`), and an unconditional positive `[Nontrivial]`
  Schanuel exponential witness (`AddChar.FreeExpField`, `AddChar.freeSchanuelExp`,
  `AddChar.isSchanuelExp_freeSchanuelExp`).

## Main declarations

- `AddChar.expField`, `AddChar.expTrdegNat`, `AddChar.zilberPredim`,
  `AddChar.isSubmodular_zilberPredim`: Zilber's exponential predimension and its submodularity.
- `AddChar.IsSchanuelExp`, `AddChar.schanuelClosure`: Schanuel's inequality and its induced
  Hrushovski self-sufficient closure operator.
- `AddChar.not_isSchanuelExp_one_rat`, `AddChar.FreeExpGroup`, `AddChar.FreeExpRing`,
  `AddChar.FreeExpField`, `AddChar.freeExpLinearEmb`, `AddChar.freeSchanuelExp`,
  `AddChar.isSchanuelExp_freeSchanuelExp`: negative and positive Schanuel witnesses.
-/

@[expose] public section

open scoped Cardinal

namespace AddChar

section ZilberPredim

variable {F : Type*} [Field F] [CharZero F]

/-- The intermediate field $\mathbb{Q}(A, E(A))$ generated over $\mathbb{Q}$ by a
$\mathbb{Q}$-subspace $A \le F$ together with its image under an additive character $E : F \to F$.
-/
def expField (E : AddChar F F) (A : Submodule ℚ F) : IntermediateField ℚ F :=
  IntermediateField.adjoin ℚ ((A : Set F) ∪ E '' (A : Set F))

/-- Definitional equality for `AddChar.expField`. -/
lemma expField_def (E : AddChar F F) (A : Submodule ℚ F) :
    E.expField A = IntermediateField.adjoin ℚ ((A : Set F) ∪ E '' (A : Set F)) :=
  rfl

/-- Every element of $A$ belongs to `E.expField A`. -/
theorem mem_expField_of_mem (E : AddChar F F) {A : Submodule ℚ F} {x : F} (hx : x ∈ A) :
    x ∈ E.expField A :=
  IntermediateField.subset_adjoin ℚ _ (Or.inl hx)

/-- The exponential image $E(x)$ of every $x \in A$ belongs to `E.expField A`. -/
theorem apply_mem_expField_of_mem (E : AddChar F F) {A : Submodule ℚ F} {x : F} (hx : x ∈ A) :
    E x ∈ E.expField A :=
  IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨x, hx, rfl⟩)

/-- Monotonicity of `AddChar.expField` with respect to $\mathbb{Q}$-subspace inclusion. -/
theorem expField_mono (E : AddChar F F) : Monotone E.expField := by
  intro A B hAB
  exact IntermediateField.adjoin_le_iff.mpr
    (Set.union_subset
      (fun x hx ↦ E.mem_expField_of_mem (hAB hx))
      (by rintro _ ⟨x, hx, rfl⟩; exact E.apply_mem_expField_of_mem (hAB hx)))

/-- Over the zero $\mathbb{Q}$-subspace, $\mathbb{Q}(\bot, E(\bot)) = \bot$. -/
@[simp]
theorem expField_bot (E : AddChar F F) : E.expField ⊥ = ⊥ := by
  rw [eq_bot_iff, expField_def, IntermediateField.adjoin_le_iff]
  rintro x (hx | ⟨a, ha, rfl⟩)
  · rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    rw [hx]
    exact zero_mem ⊥
  · rw [SetLike.mem_coe, Submodule.mem_bot] at ha
    rw [ha, E.map_zero_eq_one]
    exact one_mem ⊥

/-- Compositum identity: $\mathbb{Q}(A + B, E(A + B)) = \mathbb{Q}(A, E(A)) \sqcup
\mathbb{Q}(B, E(B))$ because $a + b$ and $E(a + b) = E(a) E(b)$ lie in the compositum. -/
@[simp]
theorem expField_sup (E : AddChar F F) (A B : Submodule ℚ F) :
    E.expField (A ⊔ B) = E.expField A ⊔ E.expField B := by
  refine le_antisymm ?_ (sup_le (E.expField_mono le_sup_left) (E.expField_mono le_sup_right))
  rw [expField_def, IntermediateField.adjoin_le_iff]
  rintro x (hx | ⟨z, hz, rfl⟩)
  · rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact add_mem
      (le_sup_left (a := E.expField A) (b := E.expField B) (E.mem_expField_of_mem ha))
      (le_sup_right (a := E.expField A) (b := E.expField B) (E.mem_expField_of_mem hb))
  · rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
    rw [E.map_add_eq_mul]
    exact mul_mem
      (le_sup_left (a := E.expField A) (b := E.expField B) (E.apply_mem_expField_of_mem ha))
      (le_sup_right (a := E.expField A) (b := E.expField B) (E.apply_mem_expField_of_mem hb))

/-- Intersection inclusion: $\mathbb{Q}(A \cap B, E(A \cap B)) \le \mathbb{Q}(A, E(A)) \sqcap
\mathbb{Q}(B, E(B))$. -/
theorem expField_inf_le (E : AddChar F F) (A B : Submodule ℚ F) :
    E.expField (A ⊓ B) ≤ E.expField A ⊓ E.expField B :=
  le_inf (E.expField_mono inf_le_left) (E.expField_mono inf_le_right)

/-- Transcendence-degree upper bound: for any $\mathbb{Q}$-subspace $A \le F$,
$\mathrm{trdeg}_{\mathbb{Q}}\,\mathbb{Q}(A, E(A)) \le 2 \dim_{\mathbb{Q}} A$, because clearing
denominators over a $\mathbb{Q}$-basis $B$ of $A$ renders every $E(a)$ ($a \in A$) radical over
$\mathbb{Q}(B, E(B))$. -/
theorem trdeg_expField_le (E : AddChar F F) (A : Submodule ℚ F) :
    Algebra.trdeg ℚ (E.expField A) ≤ 2 * Module.rank ℚ A := by
  classical
  let K := E.expField A
  let ι := Module.Basis.ofVectorSpaceIndex ℚ A
  let b : Module.Basis ι ℚ A := Module.Basis.ofVectorSpace ℚ A
  have hmem_b (i : ι) : ((b i : A) : F) ∈ K := E.mem_expField_of_mem (b i).property
  have hmem_Eb (i : ι) : E (b i) ∈ K := E.apply_mem_expField_of_mem (b i).property
  let S : Set K := (Set.range fun i : ι ↦ (⟨b i, hmem_b i⟩ : K)) ∪
    (Set.range fun i : ι ↦ (⟨E (b i), hmem_Eb i⟩ : K))
  let R₀ : Subalgebra ℚ K := Algebra.adjoin ℚ S
  let K₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ S
  have hrepr_sum (u : A) :
      (u : F) = ∑ i ∈ (b.repr u).support, b.repr u i • ((b i : A) : F) := by
    have hlin := congrArg A.subtype (b.linearCombination_repr u).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hlin
    simpa only [A.coe_subtype, map_smul] using hlin
  have hK₀_K : Algebra.IsAlgebraic K₀ K := by
    let M_alg : IntermediateField ℚ F :=
      ((algebraicClosure K₀ K).restrictScalars ℚ).map K.val
    have hsub : (A : Set F) ∪ E '' (A : Set F) ⊆ M_alg := by
      rintro x (hx | ⟨a, ha, rfl⟩)
      · have hxK : x ∈ K := E.mem_expField_of_mem hx
        refine ⟨⟨x, hxK⟩, ?_, rfl⟩
        change (⟨x, hxK⟩ : K) ∈ algebraicClosure K₀ K
        rw [mem_algebraicClosure_iff]
        have hmemK₀ : (⟨x, hxK⟩ : K) ∈ K₀ := by
          have hval : (⟨x, hxK⟩ : K) = ∑ i ∈ (b.repr ⟨x, hx⟩).support,
              b.repr ⟨x, hx⟩ i • (⟨b i, hmem_b i⟩ : K) := by
            apply Subtype.val_injective
            have hsumK : ∀ s : Finset ι,
                ((∑ i ∈ s, b.repr ⟨x, hx⟩ i • (⟨b i, hmem_b i⟩ : K) : K) : F) =
                  ∑ i ∈ s, b.repr ⟨x, hx⟩ i • ((b i : A) : F) := by
              intro s
              induction s using Finset.cons_induction with
              | empty => simp
              | cons j t _ ih =>
                rw [Finset.sum_cons, Finset.sum_cons, IntermediateField.coe_add, ih]
                rfl
            exact (hrepr_sum ⟨x, hx⟩).trans (hsumK (b.repr ⟨x, hx⟩).support).symm
          rw [hval]
          refine sum_mem fun i _ ↦ K₀.toSubalgebra.smul_mem ?_ _
          exact IntermediateField.subset_adjoin ℚ S (Or.inl ⟨i, rfl⟩)
        exact isAlgebraic_algebraMap (R := K₀) (A := K) ⟨⟨x, hxK⟩, hmemK₀⟩
      · have hEaK : E a ∈ K := E.apply_mem_expField_of_mem ha
        refine ⟨⟨E a, hEaK⟩, ?_, rfl⟩
        change (⟨E a, hEaK⟩ : K) ∈ algebraicClosure K₀ K
        rw [mem_algebraicClosure_iff]
        set f := b.repr ⟨a, ha⟩
        set d : ℕ := ∏ i ∈ f.support, (f i).den
        have hd_ne : d ≠ 0 := (Finset.prod_pos fun i _ ↦ (f i).pos).ne'
        have hex (i : ι) : ∃ m : ℤ, (d : ℚ) * f i = m := by
          by_cases hi : i ∈ f.support
          · rcases Finset.dvd_prod_of_mem (fun j ↦ (f j).den) hi with ⟨k, hk⟩
            have hd_eq : d = (f i).den * k := hk
            refine ⟨(k : ℤ) * (f i).num, ?_⟩
            calc (d : ℚ) * f i
              _ = (k : ℚ) * (f i * (f i).den) := by rw [hd_eq]; push_cast; ring
              _ = (k : ℚ) * (f i).num := by rw [Rat.mul_den_eq_num]
              _ = ↑((k : ℤ) * (f i).num) := by push_cast; rfl
          · rw [Finsupp.notMem_support_iff.mp hi, mul_zero]
            exact ⟨0, Int.cast_zero.symm⟩
        choose m hm using hex
        have hda : d • a = ∑ i ∈ f.support, m i • ((b i : A) : F) := by
          calc d • a
            _ = (d : ℚ) • a := (Nat.cast_smul_eq_nsmul ℚ d a).symm
            _ = (d : ℚ) • ∑ i ∈ f.support, f i • ((b i : A) : F) := by rw [← hrepr_sum ⟨a, ha⟩]
            _ = ∑ i ∈ f.support, ((d : ℚ) * f i) • ((b i : A) : F) := by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ smul_smul (d : ℚ) (f i) _
            _ = ∑ i ∈ f.support, (m i : ℚ) • ((b i : A) : F) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hm i]
            _ = ∑ i ∈ f.support, m i • ((b i : A) : F) :=
              Finset.sum_congr rfl fun i _ ↦ Int.cast_smul_eq_zsmul ℚ (m i) _
        let cK₀ : K₀ := ∏ i ∈ f.support,
          (⟨⟨E (b i), hmem_Eb i⟩, IntermediateField.subset_adjoin ℚ S (Or.inr ⟨i, rfl⟩)⟩ : K₀) ^
            (m i)
        have hpow : (⟨E a, hEaK⟩ : K) ^ d = algebraMap K₀ K cK₀ := by
          apply Subtype.val_injective
          have hsum_prod : ∀ s : Finset ι,
              E (∑ i ∈ s, m i • ((b i : A) : F)) = ∏ i ∈ s, (E (b i)) ^ (m i) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons j t _ ih =>
              rw [Finset.sum_cons, E.map_add_eq_mul, E.map_zsmul_eq_zpow, ih, Finset.prod_cons]
          have hc_val : ((algebraMap K₀ K cK₀ : K) : F) = ∏ i ∈ f.support, (E (b i)) ^ (m i) := by
            have hprodK₀ : ∀ s : Finset ι,
                ((algebraMap K₀ K (∏ i ∈ s,
                  (⟨⟨E (b i), hmem_Eb i⟩, IntermediateField.subset_adjoin ℚ S (Or.inr ⟨i, rfl⟩)⟩ :
                    K₀) ^ (m i)) : K) : F) = ∏ i ∈ s, (E (b i)) ^ (m i) := by
              intro s
              induction s using Finset.cons_induction with
              | empty => simp
              | cons j t _ ih =>
                rw [Finset.prod_cons, Finset.prod_cons, map_mul, IntermediateField.coe_mul, ih,
                  map_zpow₀, ← K.coe_val, map_zpow₀]
                rfl
            exact hprodK₀ f.support
          rw [IntermediateField.coe_pow, ← E.map_nsmul_eq_pow, hda, hc_val]
          exact hsum_prod f.support
        refine ⟨Polynomial.X ^ d - Polynomial.C cK₀, ?_, ?_⟩
        · exact (Polynomial.monic_X_pow_sub_C cK₀ hd_ne).ne_zero
        · simp [hpow]
    have hK_le : K ≤ M_alg := IntermediateField.adjoin_le_iff.mpr hsub
    refine ⟨fun z ↦ ?_⟩
    rcases hK_le z.property with ⟨w, hw, hw_eq⟩
    obtain rfl : w = z := Subtype.val_injective hw_eq
    exact mem_algebraicClosure_iff.mp hw
  have htr_R₀ : Algebra.trdeg R₀ K = 0 := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    rw [← TauCeti.trdeg_eq_of_isAlgebraic_base (R := R₀) (S := K₀) (A := K)]
    exact trdeg_eq_zero
  let _ : Algebra.IsAlgebraic R₀ K := trdeg_eq_zero_iff.mp htr_R₀
  calc Algebra.trdeg ℚ K
    _ ≤ #S := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ S
    _ ≤ #(Set.range fun i : ι ↦ (⟨b i, hmem_b i⟩ : K)) +
          #(Set.range fun i : ι ↦ (⟨E (b i), hmem_Eb i⟩ : K)) := Cardinal.mk_union_le _ _
    _ ≤ #ι + #ι := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
    _ = 2 * #ι := (two_mul #ι).symm
    _ = 2 * Module.rank ℚ A := by rw [b.mk_eq_rank'']

/-- Finiteness of transcendence degree: for any finite-dimensional $\mathbb{Q}$-subspace $A \le F$,
$\mathrm{trdeg}_{\mathbb{Q}}\,\mathbb{Q}(A, E(A)) < \aleph_0$. -/
theorem trdeg_expField_lt_aleph0 (E : AddChar F F) (A : Submodule ℚ F) [Module.Finite ℚ A] :
    Algebra.trdeg ℚ (E.expField A) < Cardinal.aleph0 := by
  refine (E.trdeg_expField_le A).trans_lt ?_
  exact Cardinal.mul_lt_aleph0 (by simp) (Module.rank_lt_aleph0 ℚ A)

/-- Natural-number transcendence degree $\mathrm{trdeg}_{\mathbb{Q}}\,\mathbb{Q}(A, E(A))$ for a
finitely generated $\mathbb{Q}$-subspace $A \le F$. -/
noncomputable def expTrdegNat (E : AddChar F F) (A : {A : Submodule ℚ F // A.FG}) : ℕ :=
  (Algebra.trdeg ℚ (E.expField A.val)).toNat

/-- Cardinal cast of `AddChar.expTrdegNat` equals `Algebra.trdeg ℚ (E.expField A.val)`. -/
@[simp]
theorem cast_expTrdegNat (E : AddChar F F) (A : {A : Submodule ℚ F // A.FG}) :
    (E.expTrdegNat A : Cardinal) = Algebra.trdeg ℚ (E.expField A.val) := by
  have : Module.Finite ℚ A.val := Module.Finite.iff_fg.mpr A.property
  exact Cardinal.cast_toNat_of_lt_aleph0 (E.trdeg_expField_lt_aleph0 A.val)

/-- Exponential transcendence degree of the zero subspace is $0$. -/
@[simp]
theorem expTrdegNat_bot (E : AddChar F F) :
    E.expTrdegNat ⊥ = 0 := by
  rw [← Nat.cast_inj (R := Cardinal), E.cast_expTrdegNat, Submodule.coe_bot_fg, E.expField_bot,
    Nat.cast_zero]
  exact trdeg_eq_zero

/-- Natural-number transcendence-degree bound:
$\mathrm{trdeg}_{\mathbb{Q}}\,\mathbb{Q}(A, E(A)) \le 2 \dim_{\mathbb{Q}} A$. -/
theorem expTrdegNat_le_two_mul_fgDimNat (E : AddChar F F)
    (A : {A : Submodule ℚ F // A.FG}) :
    E.expTrdegNat A ≤ 2 * Submodule.fgDimNat A := by
  rw [← Nat.cast_le (α := Cardinal), E.cast_expTrdegNat, Nat.cast_mul, Nat.cast_ofNat,
    Submodule.cast_fgDimNat]
  exact E.trdeg_expField_le A.val

/-- Submodularity of natural-number exponential transcendence degree on finitely generated
$\mathbb{Q}$-subspaces of $F$. -/
theorem expTrdegNat_sup_add_inf_le (E : AddChar F F)
    (A B : {A : Submodule ℚ F // A.FG}) :
    E.expTrdegNat (A ⊔ B) + E.expTrdegNat (A ⊓ B) ≤ E.expTrdegNat A + E.expTrdegNat B := by
  rw [← Nat.cast_le (α := Cardinal), Nat.cast_add, Nat.cast_add,
    E.cast_expTrdegNat, E.cast_expTrdegNat, E.cast_expTrdegNat, E.cast_expTrdegNat,
    Submodule.coe_sup_fg, Submodule.coe_inf_fg]
  have hsup_eq :
      Algebra.trdeg ℚ (E.expField (A.val ⊔ B.val)) =
        Algebra.trdeg ℚ ↥(E.expField A.val ⊔ E.expField B.val) :=
    (IntermediateField.equivOfEq (E.expField_sup A.val B.val)).trdeg_eq
  have hinf_le :
      Algebra.trdeg ℚ (E.expField (A.val ⊓ B.val)) ≤
        Algebra.trdeg ℚ ↥(E.expField A.val ⊓ E.expField B.val) := by
    let inc := IntermediateField.inclusion (E.expField_inf_le A.val B.val)
    exact trdeg_le_of_injective inc inc.injective
  calc Algebra.trdeg ℚ (E.expField (A.val ⊔ B.val)) +
        Algebra.trdeg ℚ (E.expField (A.val ⊓ B.val))
    _ ≤ Algebra.trdeg ℚ ↥(E.expField A.val ⊔ E.expField B.val) +
          Algebra.trdeg ℚ ↥(E.expField A.val ⊓ E.expField B.val) := by
      rw [hsup_eq]
      exact add_le_add_right hinf_le _
    _ ≤ Algebra.trdeg ℚ (E.expField A.val) + Algebra.trdeg ℚ (E.expField B.val) :=
      IntermediateField.trdeg_sup_add_trdeg_inf_le (E.expField A.val) (E.expField B.val)

/-- Zilber's exponential predimension
$\delta_E(A) = \mathrm{trdeg}_{\mathbb{Q}}\,\mathbb{Q}(A, E(A)) -
\dim_{\mathbb{Q}} A \in \mathbb{Z}$
on finitely generated $\mathbb{Q}$-subspaces $A \le F$. -/
noncomputable def zilberPredim (E : AddChar F F) (A : {A : Submodule ℚ F // A.FG}) : ℤ :=
  (E.expTrdegNat A : ℤ) - (Submodule.fgDimNat A : ℤ)

/-- Definitional equality for `AddChar.zilberPredim`. -/
lemma zilberPredim_def (E : AddChar F F) (A : {A : Submodule ℚ F // A.FG}) :
    E.zilberPredim A = (E.expTrdegNat A : ℤ) - (Submodule.fgDimNat A : ℤ) :=
  rfl

/-- Zilber predimension of the zero subspace is $0$. -/
@[simp]
theorem zilberPredim_bot (E : AddChar F F) :
    E.zilberPredim ⊥ = 0 := by
  simp [zilberPredim_def]

/-- Zilber's exponential predimension $\delta_E$ is submodular on the lattice of finitely generated
$\mathbb{Q}$-subspaces of $F$. -/
theorem isSubmodular_zilberPredim (E : AddChar F F) :
    TauCeti.IsSubmodular E.zilberPredim := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  have htr := E.expTrdegNat_sup_add_inf_le A B
  have hdim := Submodule.fgDimNat_sup_add_inf A B
  simp only [zilberPredim_def]
  omega

/-- Schanuel's inequality predicate for an additive character $E : F \to F$: every finitely
generated $\mathbb{Q}$-subspace $A \le F$ has nonnegative Zilber predimension $\delta_E(A) \ge 0$.
-/
def IsSchanuelExp (E : AddChar F F) : Prop :=
  ∀ A : {A : Submodule ℚ F // A.FG}, 0 ≤ E.zilberPredim A

/-- Definitional equality for `AddChar.IsSchanuelExp`. -/
lemma isSchanuelExp_def (E : AddChar F F) :
    E.IsSchanuelExp = ∀ A : {A : Submodule ℚ F // A.FG}, 0 ≤ E.zilberPredim A :=
  rfl

/-- Unfolding equivalence for `AddChar.IsSchanuelExp`. -/
@[simp, grind =]
lemma isSchanuelExp_iff {E : AddChar F F} :
    E.IsSchanuelExp ↔ ∀ A : {A : Submodule ℚ F // A.FG}, 0 ≤ E.zilberPredim A :=
  Iff.rfl

/-- Zilber--Schanuel exponential hull closure operator on finitely generated $\mathbb{Q}$-subspaces
of $F$, obtained from `TauCeti.IsSubmodular.selfSufficientClosure` for `E.zilberPredim` whenever
$E$ satisfies Schanuel's inequality. -/
noncomputable def schanuelClosure {E : AddChar F F} (hE : E.IsSchanuelExp) :
    ClosureOperator {A : Submodule ℚ F // A.FG} :=
  E.isSubmodular_zilberPredim.selfSufficientClosure hE

/-- Definitional equality for `AddChar.schanuelClosure`. -/
lemma schanuelClosure_def {E : AddChar F F} (hE : E.IsSchanuelExp) :
    schanuelClosure hE = E.isSubmodular_zilberPredim.selfSufficientClosure hE :=
  rfl

/-- Evaluation of `AddChar.schanuelClosure` as the Zilber self-sufficient hull. -/
@[simp]
theorem schanuelClosure_apply {E : AddChar F F} (hE : E.IsSchanuelExp)
    (A : {A : Submodule ℚ F // A.FG}) :
    schanuelClosure hE A = E.isSubmodular_zilberPredim.selfSufficientHull hE A :=
  rfl

/-- Closed subspaces for `AddChar.schanuelClosure` are the $\delta_E$-self-sufficient subspaces. -/
@[simp]
theorem isClosed_schanuelClosure_iff {E : AddChar F F} (hE : E.IsSchanuelExp)
    {A : {A : Submodule ℚ F // A.FG}} :
    (schanuelClosure hE).IsClosed A ↔ TauCeti.IsSelfSufficient E.zilberPredim A :=
  Iff.rfl

/-- `AddChar.schanuelClosure` minimizes `E.zilberPredim` on $\mathrm{Ici}\,A$. -/
theorem isMinOn_schanuelClosure {E : AddChar F F} (hE : E.IsSchanuelExp)
    (A : {A : Submodule ℚ F // A.FG}) :
    IsMinOn E.zilberPredim (Set.Ici A) (schanuelClosure hE A) :=
  E.isSubmodular_zilberPredim.isMinOn_Ici_selfSufficientHull hE A

/-- Under Schanuel's inequality, the zero subspace is self-sufficient for `E.zilberPredim`. -/
theorem isSelfSufficient_zilberPredim_bot {E : AddChar F F} (hE : E.IsSchanuelExp) :
    TauCeti.IsSelfSufficient E.zilberPredim ⊥ := by
  intro B _
  rw [E.zilberPredim_bot]
  exact hE B

/-- Under Schanuel's inequality, the zero subspace is fixed by `AddChar.schanuelClosure`. -/
theorem schanuelClosure_bot {E : AddChar F F} (hE : E.IsSchanuelExp) :
    schanuelClosure hE ⊥ = ⊥ := by
  refine ClosureOperator.IsClosed.closure_eq ?_
  rw [isClosed_schanuelClosure_iff, TauCeti.isSelfSufficient_iff]
  intro B _
  rw [E.zilberPredim_bot]
  exact hE B

end ZilberPredim

/-! ### Non-Vacuity and Separation Witnesses for `IsSchanuelExp` and `IsSelfSufficient` -/

section SchanuelWitnesses

private lemma zilberPredim_one_rat_top :
    (1 : AddChar ℚ ℚ).zilberPredim ⟨⊤, Module.Finite.fg_top⟩ = -1 := by
  let topFG : {A : Submodule ℚ ℚ // A.FG} := ⟨⊤, Module.Finite.fg_top⟩
  have htr : (1 : AddChar ℚ ℚ).expTrdegNat topFG = 0 := by
    rw [← Nat.cast_inj (R := Cardinal), cast_expTrdegNat, Nat.cast_zero]
    exact trdeg_eq_zero
  have hdim : Submodule.fgDimNat topFG = 1 := by
    change Module.finrank ℚ (⊤ : Submodule ℚ ℚ) = 1
    rw [LinearEquiv.finrank_eq Submodule.topEquiv, Module.finrank_self]
  rw [zilberPredim_def, htr, hdim]
  rfl

/-- Negative witness on $\mathbb{Q}$: the trivial additive character $1 : \mathbb{Q} \to \mathbb{Q}$
violates Schanuel's inequality because $\delta_1(\mathbb{Q}) = 0 - 1 = -1 < 0$. -/
theorem not_isSchanuelExp_one_rat : ¬ (1 : AddChar ℚ ℚ).IsSchanuelExp := by
  intro h
  have htop := h ⟨⊤, Module.Finite.fg_top⟩
  rw [zilberPredim_one_rat_top] at htop
  omega

/-- Negative self-sufficiency witness: $\bot$ is not self-sufficient for $\delta_1$ on $\mathbb{Q}$,
since $\delta_1(\bot) = 0 > -1 = \delta_1(\top)$. -/
theorem not_isSelfSufficient_zilberPredim_one_bot :
    ¬ TauCeti.IsSelfSufficient (1 : AddChar ℚ ℚ).zilberPredim ⊥ := by
  intro h
  have hle := h ⟨⊤, Module.Finite.fg_top⟩ bot_le
  rw [zilberPredim_bot, zilberPredim_one_rat_top] at hle
  omega

/-- Positive self-sufficiency witness on the same nontrivial lattice: the top subspace
$\mathbb{Q} \le \mathbb{Q}$ is self-sufficient for $\delta_1$. -/
theorem isSelfSufficient_zilberPredim_one_top :
    TauCeti.IsSelfSufficient (1 : AddChar ℚ ℚ).zilberPredim
      ⟨⊤, Module.Finite.fg_top⟩ := by
  intro B hB
  have heq : B = ⟨⊤, Module.Finite.fg_top⟩ :=
    Subtype.ext (top_unique hB)
  rw [heq]

/-- Lexicographically ordered rational finitely supported sequences $\mathrm{Lex}(\mathbb{N} \to_0
\mathbb{Q})$, serving as the ordered torsion-free exponent group for `AddChar.FreeExpField`. -/
abbrev FreeExpGroup : Type := Lex (ℕ →₀ ℚ)

/-- Group algebra $\mathbb{Q}[\mathrm{Lex}(\mathbb{N} \to_0 \mathbb{Q})]$, an integral domain by
unique sums in the lexicographically ordered group `AddChar.FreeExpGroup`. -/
abbrev FreeExpRing : Type := AddMonoidAlgebra ℚ FreeExpGroup

/-- Characteristic-zero fraction field of $\mathbb{Q}[\mathrm{Lex}(\mathbb{N} \to_0 \mathbb{Q})]$,
hosting an unconditional Schanuel exponential character. -/
abbrev FreeExpField : Type := FractionRing FreeExpRing

/-- `AddChar.FreeExpField` has characteristic zero as an extension of $\mathbb{Q}$. -/
instance instCharZeroFreeExpField : CharZero FreeExpField where
  cast_injective _ _ h :=
    Nat.cast_injective (R := ℚ) ((algebraMap ℚ FreeExpField).injective (by simpa using h))

/-- `AddChar.FreeExpField` is countable, hence $\mathbb{Q}$-linearly embeds into
$\mathbb{N} \to_0 \mathbb{Q}$. -/
instance instCountableFreeExpField : Countable FreeExpField := by
  have : Countable FreeExpGroup := toLex.symm.injective.countable
  have hcoeff_inj :
      Function.Injective (AddMonoidAlgebra.coeff : FreeExpRing → FreeExpGroup →₀ ℚ) :=
    fun f g h ↦ by cases f; cases g; cases h; rfl
  have : Countable FreeExpRing := hcoeff_inj.countable
  exact Function.Surjective.countable
    (f := fun p : FreeExpRing × FreeExpRing ↦
      algebraMap FreeExpRing FreeExpField p.1 / algebraMap FreeExpRing FreeExpField p.2)
    fun z ↦ by
      obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors FreeExpRing) z
      have hy0 : algebraMap FreeExpRing FreeExpField y.val ≠ 0 := by
        rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective FreeExpRing FreeExpField)]
        exact nonZeroDivisors.ne_zero y.prop
      exact ⟨(x, y.val), ((eq_div_iff hy0).mpr hxy).symm⟩

/-- Injective $\mathbb{Q}$-linear coordinate embedding of `AddChar.FreeExpField` into
$\mathbb{N} \to_0 \mathbb{Q}$, chosen via a countable $\mathbb{Q}$-vector-space basis. -/
noncomputable def freeExpLinearEmb : FreeExpField →ₗ[ℚ] (ℕ →₀ ℚ) :=
  let b := Module.Basis.ofVectorSpace ℚ FreeExpField
  let enum :=
    (Countable.exists_injective_nat (Module.Basis.ofVectorSpaceIndex ℚ FreeExpField)).choose
  (Finsupp.lmapDomain ℚ ℚ enum).comp b.repr.toLinearMap

/-- The $\mathbb{Q}$-linear coordinate map `AddChar.freeExpLinearEmb` is injective. -/
theorem freeExpLinearEmb_injective : Function.Injective freeExpLinearEmb := by
  refine (Finsupp.mapDomain_injective ?_).comp
    (Module.Basis.ofVectorSpace ℚ FreeExpField).repr.injective
  exact
    (Countable.exists_injective_nat (Module.Basis.ofVectorSpaceIndex ℚ FreeExpField)).choose_spec

/-- Explicit additive character on `AddChar.FreeExpField` sending $x$ to the formal group-ring
monomial $t^{\varphi(x)}$ inside $\mathrm{Frac}\,\mathbb{Q}[\mathrm{Lex}(\mathbb{N} \to_0
\mathbb{Q})]$. -/
noncomputable def freeSchanuelExp : AddChar FreeExpField FreeExpField where
  toFun x := algebraMap FreeExpRing FreeExpField
    (AddMonoidAlgebra.single (toLex (freeExpLinearEmb x)) 1)
  map_zero_eq_one' := by
    have hone : (AddMonoidAlgebra.single (0 : FreeExpGroup) (1 : ℚ)) = 1 := rfl
    simp [hone]
  map_add_eq_mul' x y := by
    simp only [map_add, toLex_add, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

/-- Function-level definitional formula for `AddChar.freeSchanuelExp`. -/
lemma freeSchanuelExp_def :
    ⇑freeSchanuelExp = fun x ↦
      algebraMap FreeExpRing FreeExpField
        (AddMonoidAlgebra.single (toLex (freeExpLinearEmb x)) 1) :=
  rfl

/-- Pointwise evaluation of `AddChar.freeSchanuelExp` as the group-ring monomial
$t^{\varphi(x)}$. -/
@[simp, grind =]
lemma freeSchanuelExp_apply (x : FreeExpField) :
    freeSchanuelExp x =
      algebraMap FreeExpRing FreeExpField
        (AddMonoidAlgebra.single (toLex (freeExpLinearEmb x)) 1) :=
  rfl

private lemma isSchanuelExp_of_monomial_factor {F : Type} [Field F] [CharZero F]
    {E : AddChar F F} (φ : F →+ (ℕ →₀ ℚ)) (hφ : Function.Injective φ)
    (j : FreeExpRing →+* F) (hj : Function.Injective j)
    (hE : ∀ x : F, E x = j (AddMonoidAlgebra.single (toLex (φ x)) 1)) :
    E.IsSchanuelExp := by
  classical
  rw [isSchanuelExp_iff]
  intro A
  rw [zilberPredim_def, sub_nonneg, Int.ofNat_le, ← Nat.cast_le (α := Cardinal),
    E.cast_expTrdegNat, Submodule.cast_fgDimNat]
  have : Module.Finite ℚ A.val := Module.Finite.iff_fg.mpr A.property
  let K := E.expField A.val
  let n := Module.finrank ℚ A.val
  let v : Module.Basis (Fin n) ℚ A.val := Module.finBasis ℚ A.val
  have hmem (i : Fin n) : E (v i) ∈ K :=
    E.apply_mem_expField_of_mem (v i).property
  let g : Fin n → K := fun i ↦ ⟨E (v i), hmem i⟩
  suffices hind : AlgebraicIndependent ℚ g by
    calc Module.rank ℚ A.val
      _ = (n : Cardinal) := (Module.finrank_eq_rank ℚ A.val).symm
      _ = #(Fin n) := (Cardinal.mk_fin n).symm
      _ ≤ Algebra.trdeg ℚ K := hind.cardinalMk_le_trdeg
  let φ_lin : F →ₗ[ℚ] (ℕ →₀ ℚ) :=
    { toAddHom := φ.toAddHom
      map_smul' q x := by
        have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hqx : q.den • (q • x) = q.num • x := by
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm, Rat.mul_den_eq_num,
            Int.cast_smul_eq_zsmul]
        have happ := congrArg φ hqx
        rw [map_nsmul, map_zsmul, ← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at happ
        calc φ (q • x)
          _ = (q.den : ℚ)⁻¹ • ((q.den : ℚ) • φ (q • x)) := by
            rw [smul_smul, inv_mul_cancel₀ hden_ne, one_smul]
          _ = (q.den : ℚ)⁻¹ • ((q.num : ℚ) • φ x) := by rw [happ]
          _ = q • φ x := by
            rw [smul_smul, inv_mul_eq_div, Rat.num_div_den] }
  let w : Fin n → (ℕ →₀ ℚ) := fun i ↦ φ_lin (v i)
  have hw_li : LinearIndependent ℚ w := by
    have hv_li : LinearIndependent ℚ (fun i : Fin n ↦ ((v i : A.val) : F)) :=
      v.linearIndependent.map' A.val.subtype A.val.ker_subtype
    exact hv_li.map' φ_lin (LinearMap.ker_eq_bot.mpr hφ)
  let u : Fin n → FreeExpRing := fun i ↦ AddMonoidAlgebra.single (toLex (w i)) 1
  have hone : (AddMonoidAlgebra.single (0 : FreeExpGroup) (1 : ℚ)) = 1 := rfl
  have hu_ind : AlgebraicIndependent ℚ u := by
    rw [algebraicIndependent_iff]
    intro p hp
    ext m
    rw [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
    let ψ : (Fin n →₀ ℕ) → FreeExpGroup := fun c ↦ toLex (∑ i : Fin n, (c i : ℚ) • w i)
    have hψ_inj : Function.Injective ψ := by
      intro c₁ c₂ hc
      have hsum : ∑ i : Fin n, (c₁ i : ℚ) • w i = ∑ i : Fin n, (c₂ i : ℚ) • w i :=
        toLex.injective hc
      have hli := Fintype.linearIndependent_iff.mp hw_li
      have hdiff : ∑ i : Fin n, ((c₁ i : ℚ) - (c₂ i : ℚ)) • w i = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]
      ext i
      have hi := sub_eq_zero.mp (hli (fun j ↦ (c₁ j : ℚ) - (c₂ j : ℚ)) hdiff i)
      exact Nat.cast_injective hi
    have hprod : ∀ c : Fin n →₀ ℕ,
        (∏ i : Fin n, u i ^ c i) = AddMonoidAlgebra.single (ψ c) 1 := by
      intro c
      have hpow : ∀ i : Fin n,
          u i ^ c i = AddMonoidAlgebra.single (toLex ((c i : ℚ) • w i)) 1 := by
        intro i
        induction c i with
        | zero => simp [hone]
        | succ k ih =>
          dsimp only [u]
          rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, ← toLex_add]
          congr 2
          push_cast
          rw [add_smul, one_smul]
      simp_rw [hpow]
      have hfin : ∀ s : Finset (Fin n),
          (∏ i ∈ s, (AddMonoidAlgebra.single (toLex ((c i : ℚ) • w i)) 1 : FreeExpRing)) =
            AddMonoidAlgebra.single (toLex (∑ i ∈ s, (c i : ℚ) • w i)) 1 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [hone]
        | cons r t _ ih =>
          rw [Finset.prod_cons, ih, AddMonoidAlgebra.single_mul_single, one_mul, ← toLex_add,
            Finset.sum_cons]
      exact hfin Finset.univ
    have haeval : MvPolynomial.aeval u p =
        ∑ c ∈ p.support, AddMonoidAlgebra.single (ψ c) (p.coeff c) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Algebra.smul_def, hprod c, AddMonoidAlgebra.smul_single', mul_one]
    have hcoeff0 : (MvPolynomial.aeval u p).coeff (ψ m) = 0 := by
      rw [hp, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
    rw [haeval] at hcoeff0
    have hsum_coeff : ∀ s : Finset (Fin n →₀ ℕ),
        (∑ c ∈ s, (AddMonoidAlgebra.single (ψ c) (p.coeff c) : FreeExpRing)).coeff (ψ m) =
          ∑ c ∈ s, (Finsupp.single (ψ c) (p.coeff c)) (ψ m) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons r t _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, add_apply,
          AddMonoidAlgebra.coeff_single, ih]
    rw [hsum_coeff] at hcoeff0
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m] at hcoeff0
      · simpa using hcoeff0
      · intro c _ hcm
        exact Finsupp.single_eq_of_ne (hψ_inj.ne hcm.symm)
      · intro h
        exact absurd hm h
    · exact MvPolynomial.notMem_support_iff.mp hm
  let j_alg : FreeExpRing →ₐ[ℚ] F :=
    { toRingHom := j
      commutes' q := by
        have hcomp : j.comp (algebraMap ℚ FreeExpRing) = algebraMap ℚ F :=
          Subsingleton.elim _ _
        exact RingHom.congr_fun hcomp q }
  have huF : AlgebraicIndependent ℚ (fun i : Fin n ↦ E (v i)) := by
    have hmap := hu_ind.map' (f := j_alg) hj
    have hfn : (j_alg ∘ u) = fun i : Fin n ↦ E (v i) := by
      ext i
      exact (hE (v i)).symm
    rwa [hfn] at hmap
  exact huF.of_comp K.val

/-- Positive `[Nontrivial]` witness: `AddChar.freeSchanuelExp` satisfies Schanuel's inequality
unconditionally on `AddChar.FreeExpField`, because $\mathbb{Q}$-linearly independent elements map
to algebraically independent monomials in $\mathbb{Q}[\mathrm{Lex}(\mathbb{N} \to_0 \mathbb{Q})]$.
-/
theorem isSchanuelExp_freeSchanuelExp : freeSchanuelExp.IsSchanuelExp :=
  isSchanuelExp_of_monomial_factor
    freeExpLinearEmb.toAddMonoidHom
    freeExpLinearEmb_injective
    (algebraMap FreeExpRing FreeExpField)
    (IsFractionRing.injective FreeExpRing FreeExpField)
    freeSchanuelExp_apply

end SchanuelWitnesses

end AddChar
