module

public import PaperLib.RingTheory.GradedResolution.BettiSplitting
public import PaperLib.RingTheory.GradedResolution.DisjointSum

import PaperLib.RingTheory.GradedResolution.Polarization
import PaperLib.RingTheory.GradedResolution.RegularSequencePowers

/-!
# Linear Resolutions and Graded Betti Numbers of Powers of the Variable Ideal

Over a field `k` and finite variable type `V` (`r = Fintype.card V`), this module proves that every
positive power `(idealOfVars V k) ^ d` (`1 ≤ d`) of the homogeneous maximal ideal in
`MvPolynomial V k` has a `d`-linear minimal graded free resolution via an inductive
Francisco–Hà–Van Tuyl Betti splitting on `Option V`. It derives both the Eliahou–Kervaire sum
formula and the closed-form binomial product formula for all graded Betti numbers, together with
the resulting quotient Betti numbers, Castelnuovo–Mumford regularity, and projective dimension.

## Main declarations

* `TauCeti.isHomogeneous_idealOfVars_pow`, `TauCeti.idealOfVars_pow_piece_eq_bot_of_lt`,
  `TauCeti.idealOfVars_pow_ne_top`, `TauCeti.idealOfVars_pow_ne_bot`,
  `TauCeti.idealOfVars_eq_bot_of_isEmpty`: homogeneity, low-degree piece vanishing, properness, and
  nontriviality of `(idealOfVars V k) ^ d`.
* `TauCeti.idealOfVars_option_eq_sup`, `TauCeti.idealOfVars_option_pow_eq_sup`,
  `TauCeti.map_rename_some_idealOfVars_pow`,
  `TauCeti.colon_pow_map_rename_some_idealOfVars_X_none`,
  `TauCeti.span_X_none_mul_idealOfVars_pow_inf_pow`,
  `TauCeti.span_X_none_mul_idealOfVars_pow_inf_map_pow`: `Option V` power-sum, colon, and
  intersection identities for `(idealOfVars (Option V) k) ^ d`.
* `TauCeti.sum_range_add_choose_eq`, `TauCeti.sum_range_choose_mul_choose`: hockey-stick identity
  and equivalence between the Eliahou–Kervaire sum and closed-form binomial product.
* `TauCeti.polyBetti_ofIdealObj_mul_singleton`,
  `TauCeti.isBettiSplitting_idealOfVars_pow_option`,
  `TauCeti.polyBetti_ofIdealObj_idealOfVars_pow_eq_zero_of_ne`,
  `TauCeti.eq_add_of_polyBetti_ofIdealObj_idealOfVars_pow_ne_zero`,
  `TauCeti.polyBetti_ofIdealObj_idealOfVars_pow_of_isEmpty`,
  `TauCeti.polyBetti_ofIdealObj_idealOfVars_pow_eq_sum`,
  `TauCeti.polyBetti_ofIdealObj_idealOfVars_pow`,
  `TauCeti.polyBetti_ofIdealObj_idealOfVars_pow_ite`: Betti splitting on `Option V`, `d`-linearity,
  and closed-form / sum formulas for `polyBetti` of `(idealOfVars V k) ^ d`.
* `TauCeti.polyBetti_quotientIdealObj_idealOfVars_pow_zero`,
  `TauCeti.polyBetti_quotientIdealObj_idealOfVars_pow_succ`,
  `TauCeti.polyBetti_quotientIdealObj_idealOfVars_pow_succ_eq_sum`,
  `TauCeti.polyBetti_quotientIdealObj_idealOfVars_pow_succ_eq_zero_of_ne`,
  `TauCeti.polyBetti_quotientIdealObj_idealOfVars_pow`,
  `TauCeti.polyReg_ofIdealObj_idealOfVars_pow`,
  `TauCeti.polyReg_quotientIdealObj_idealOfVars_pow`,
  `TauCeti.polyPd_ofIdealObj_idealOfVars_pow`,
  `TauCeti.polyPd_quotientIdealObj_idealOfVars_pow`: quotient Betti table, regularity, and
  projective dimension of `(idealOfVars V k) ^ d`.
* `TauCeti.witness_idealOfVars_sq_fin3_rat`: concrete `[Nontrivial]` witness on
  `(idealOfVars (Fin 3) ℚ) ^ 2` (`β_{0,2} = 6`, `β_{1,3} = 8`, `β_{2,4} = 3`, `polyReg = 2`,
  `polyPd = 2`).

## References

* Rosa Maria Miró-Roig, Josep Pérez, *Betti numbers of full Perazzo algebras*, arXiv:2501.12303
  (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped BigOperators DirectSum

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

/-! ### 1. Homogeneity, properness, and `Option`-variable identities for `(idealOfVars V k) ^ d` -/

section IdealOfVarsPowBasic

universe uV uk

attribute [local instance] mvPolynomialGradedAlgebra

/-- Every natural-number power `(idealOfVars V k) ^ d` of the variable ideal is homogeneous with
respect to `mvPolynomialGrade V k`. -/
theorem isHomogeneous_idealOfVars_pow (V : Type uV) (k : Type uk) [CommRing k] (d : ℕ) :
    ((idealOfVars V k) ^ d).IsHomogeneous (mvPolynomialGrade V k) :=
  (isHomogeneous_idealOfVars V k).pow d

/-- For `1 ≤ d` over a nontrivial commutative ring `k`, `(idealOfVars V k) ^ d` is a proper ideal
(`≠ ⊤`). -/
theorem idealOfVars_pow_ne_top {V : Type uV} {k : Type uk} [CommRing k] [Nontrivial k]
    {d : ℕ} (hd : 1 ≤ d) : (idealOfVars V k) ^ d ≠ ⊤ := fun htop ↦ by
  have hmem : (MvPolynomial.C (1 : k) : MvPolynomial V k) ∈ MvPolynomial.idealOfVars V k ^ d :=
    htop ▸ Submodule.mem_top
  rcases (MvPolynomial.C_mem_pow_idealOfVars_iff d (1 : k)).mp hmem with h10 | hd0
  · exact one_ne_zero h10
  · omega

/-- Over a nontrivial commutative ring `k` and nonempty variable type `V`, every power
`(idealOfVars V k) ^ d` is nonzero (`≠ ⊥`). -/
theorem idealOfVars_pow_ne_bot {V : Type uV} {k : Type uk} [CommRing k] [Nonempty V]
    [Nontrivial k] (d : ℕ) : (idealOfVars V k) ^ d ≠ ⊥ := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let m : MvPolynomial V k := MvPolynomial.monomial (Finsupp.single v d) (1 : k)
  have hm_mem : m ∈ (idealOfVars V k) ^ d := by
    change m ∈ MvPolynomial.idealOfVars V k ^ d
    rw [MvPolynomial.monomial_mem_pow_idealOfVars_iff d (Finsupp.single v d) one_ne_zero,
      Finsupp.degree_single]
  have hm_ne : m ≠ 0 := fun h0 ↦ by
    classical
    have hc := congrArg (fun p : MvPolynomial V k ↦ p.coeff (Finsupp.single v d)) h0
    simp [m] at hc
  exact fun hbot ↦ hm_ne ((Submodule.eq_bot_iff _).mp hbot m hm_mem)

/-- Over an empty variable type `V`, the variable ideal `idealOfVars V k` is `⊥`. -/
theorem idealOfVars_eq_bot_of_isEmpty (V : Type uV) (k : Type uk) [CommRing k] [IsEmpty V] :
    idealOfVars V k = ⊥ := by
  change Ideal.span (Set.range (MvPolynomial.X : V → MvPolynomial V k)) = ⊥
  rw [Set.range_eq_empty, Ideal.span_empty]

/-- Over `Option V`, the variable ideal `idealOfVars (Option V) k` decomposes as the join of the
extended variable ideal from `V` and the fresh variable `(X none)`. -/
theorem idealOfVars_option_eq_sup (V : Type uV) (k : Type uk) [CommRing k] :
    idealOfVars (Option V) k =
      Ideal.map (MvPolynomial.rename Option.some).toRingHom (idealOfVars V k) ⊔
        Ideal.span {MvPolynomial.X (none : Option V)} := by
  change Ideal.span (Set.range (MvPolynomial.X : Option V → MvPolynomial (Option V) k)) =
    Ideal.map (MvPolynomial.rename Option.some).toRingHom
      (Ideal.span (Set.range (MvPolynomial.X : V → MvPolynomial V k))) ⊔
      Ideal.span {MvPolynomial.X (none : Option V)}
  rw [Ideal.map_span, ← Set.range_comp]
  have hrange : Set.range (MvPolynomial.X : Option V → MvPolynomial (Option V) k) =
      Set.range ((MvPolynomial.rename Option.some).toRingHom ∘
        (MvPolynomial.X : V → MvPolynomial V k)) ∪ {MvPolynomial.X (none : Option V)} := by
    ext f
    simp only [Set.mem_range, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_X, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun ⟨o, ho⟩ ↦ ?_,
      fun h ↦ h.elim (fun ⟨v, hv⟩ ↦ ⟨some v, hv⟩) (fun hf ↦ ⟨none, hf.symm⟩)⟩
    cases o with
    | none => exact Or.inr ho.symm
    | some v => exact Or.inl ⟨v, ho⟩
  rw [hrange, Ideal.span_union]

/-- For `1 ≤ d`, `(idealOfVars (Option V) k) ^ d` decomposes as
`J₀ ^ d ⊔ Ideal.span {X none} * (idealOfVars (Option V) k) ^ (d - 1)`, where `J₀` is the
extension of `idealOfVars V k` along `Option.some`. -/
theorem idealOfVars_option_pow_eq_sup (V : Type uV) (k : Type uk) [CommRing k]
    {d : ℕ} (hd : 1 ≤ d) :
    (idealOfVars (Option V) k) ^ d =
      (Ideal.map (MvPolynomial.rename Option.some).toRingHom (idealOfVars V k)) ^ d ⊔
        Ideal.span {MvPolynomial.X (none : Option V)} *
          (idealOfVars (Option V) k) ^ (d - 1) := by
  conv_lhs => rw [idealOfVars_option_eq_sup V k]
  rw [sup_span_singleton_pow_eq _ _ hd, ← idealOfVars_option_eq_sup V k]

/-- Extending `(idealOfVars V k) ^ d` along `Option.some` equals the `d`-th power of the extended
variable ideal. -/
theorem map_rename_some_idealOfVars_pow (V : Type uV) (k : Type uk) [CommRing k] (d : ℕ) :
    Ideal.map (MvPolynomial.rename Option.some).toRingHom ((idealOfVars V k) ^ d) =
      (Ideal.map (MvPolynomial.rename Option.some).toRingHom (idealOfVars V k)) ^ d :=
  Ideal.map_pow (MvPolynomial.rename Option.some).toRingHom (idealOfVars V k) d

end IdealOfVarsPowBasic

section PieceAndColonOption

universe u

attribute [local instance] mvPolynomialGradedAlgebra

/-- Every homogeneous component of `(idealOfVars V k) ^ d` in degree `p < d` is `⊥`. -/
theorem idealOfVars_pow_piece_eq_bot_of_lt {V k : Type u} [CommRing k] {d : ℕ} {p : ℤ}
    (hp : p < d) :
    (ofIdealObj V k ((idealOfVars V k) ^ d)
      (isHomogeneous_idealOfVars_pow V k d)).grading.piece p = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext ?_
  have hxm : x.val ∈ mvPolynomialGrade V k p :=
    (GradedModuleCat.mem_ofIdeal_piece_iff (isHomogeneous_idealOfVars_pow V k d)).mp hx
  rcases lt_or_ge p 0 with hneg | hnn
  · exact (Submodule.mem_bot k).mp (mvPolynomialGrade_of_neg V k hneg ▸ hxm)
  · lift p to ℕ using hnn
    rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hxm
    have hxpow : x.val ∈ MvPolynomial.idealOfVars V k ^ d := x.property
    ext s
    change x.val.coeff s = 0
    rcases lt_or_ge s.degree d with hlt | hge
    · exact (MvPolynomial.mem_pow_idealOfVars_iff' d x.val).mp hxpow s hlt
    · exact hxm.coeff_eq_zero (by change s.degree ≠ p; omega)

/-- Over a field `k`, the fresh variable `X none` is regular modulo the `d`-th power of the
`Option.some`-extended variable ideal `J₀ ^ d`: `(J₀ ^ d).colon {X none} = J₀ ^ d`. -/
theorem colon_pow_map_rename_some_idealOfVars_X_none (V k : Type u) [Field k] (d : ℕ) :
    ((Ideal.map (MvPolynomial.rename Option.some).toRingHom (idealOfVars V k)) ^ d).colon
        ({MvPolynomial.X (none : Option V)} : Set (MvPolynomial (Option V) k)) =
      (Ideal.map (MvPolynomial.rename Option.some).toRingHom (idealOfVars V k)) ^ d := by
  rw [← map_rename_some_idealOfVars_pow V k d]
  exact colon_map_rename_some_X_none ((idealOfVars V k) ^ d)

/-- Exact intersection formula over `Option V`: for `1 ≤ d`, intersecting
`Ideal.span {X none} * (idealOfVars (Option V) k) ^ (d - 1)` with `J₀ ^ d` yields
`Ideal.span {X none} * J₀ ^ d`. -/
theorem span_X_none_mul_idealOfVars_pow_inf_pow (V k : Type u) [Field k] {d : ℕ} (hd : 1 ≤ d) :
    (Ideal.span {MvPolynomial.X (none : Option V)} * (idealOfVars (Option V) k) ^ (d - 1)) ⊓
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom (idealOfVars V k)) ^ d =
      Ideal.span {MvPolynomial.X (none : Option V)} *
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom (idealOfVars V k)) ^ d := by
  have hle : Ideal.map (MvPolynomial.rename Option.some).toRingHom (idealOfVars V k) ≤
      idealOfVars (Option V) k := by
    rw [idealOfVars_option_eq_sup V k]
    exact le_sup_left
  exact span_singleton_mul_pow_inf_pow_of_colon_eq_self hle hd
    (colon_pow_map_rename_some_idealOfVars_X_none V k d)

/-- Exact intersection formula over `Option V` written with
`Ideal.map (MvPolynomial.rename Option.some).toRingHom ((idealOfVars V k) ^ d)`. -/
theorem span_X_none_mul_idealOfVars_pow_inf_map_pow (V k : Type u) [Field k]
    {d : ℕ} (hd : 1 ≤ d) :
    (Ideal.span {MvPolynomial.X (none : Option V)} * (idealOfVars (Option V) k) ^ (d - 1)) ⊓
        Ideal.map (MvPolynomial.rename Option.some).toRingHom ((idealOfVars V k) ^ d) =
      Ideal.span {MvPolynomial.X (none : Option V)} *
        Ideal.map (MvPolynomial.rename Option.some).toRingHom ((idealOfVars V k) ^ d) := by
  rw [map_rename_some_idealOfVars_pow V k d]
  exact span_X_none_mul_idealOfVars_pow_inf_pow V k hd

end PieceAndColonOption

/-! ### 2. Hockey-stick and Eliahou–Kervaire binomial sum identities -/

section BinomialIdentities

/-- **Hockey-stick identity (`1 ≤ d` form)**: for `1 ≤ d` and any `m : ℕ`,
`∑ l ∈ Finset.range d, (l + m).choose m = (d - 1 + (m + 1)).choose (m + 1)`. -/
theorem sum_range_add_choose_eq {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ∑ l ∈ Finset.range d, (l + m).choose m = (d - 1 + (m + 1)).choose (m + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  simpa [Nat.add_assoc] using Nat.sum_range_add_choose t m

/-- **Eliahou–Kervaire sum to closed-form binomial product**: for `1 ≤ d` and all `r, i : ℕ`,
`∑ m ∈ Finset.range r, (d - 1 + m).choose m * m.choose i =
  (d + r - 1).choose (d + i) * (d + i - 1).choose i`. -/
theorem sum_range_choose_mul_choose (r : ℕ) {d : ℕ} (hd : 1 ≤ d) (i : ℕ) :
    ∑ m ∈ Finset.range r, (d - 1 + m).choose m * m.choose i =
      (d + r - 1).choose (d + i) * (d + i - 1).choose i := by
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  have ha1 : a + 1 - 1 = a := Nat.add_sub_cancel a 1
  have ha2 : a + 1 + i - 1 = a + i := by omega
  rw [ha1, ha2]
  induction r with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
      rw [ha1, Nat.choose_eq_zero_of_lt (by omega : a < a + 1 + i), zero_mul]
  | succ r ih =>
      have hsub1 : a + 1 + r - 1 = a + r := by omega
      have hsub2 : a + 1 + (r + 1) - 1 = a + r + 1 := by omega
      rw [hsub1] at ih
      rw [Finset.sum_range_succ, ih, hsub2]
      have hterm : (a + r).choose r * r.choose i = (a + r).choose (a + i) * (a + i).choose i := by
        have h1 : (a + r).choose (a + i) * (a + i).choose a = (a + r).choose a * r.choose i := by
          simpa using Nat.choose_mul (n := a + r) (k := a + i) (s := a) (Nat.le_add_right a i)
        have h2 : (a + i).choose a = (a + i).choose i := by
          rw [add_comm a i]; exact Nat.choose_symm_add.symm
        have h3 : (a + r).choose a = (a + r).choose r := by
          rw [add_comm a r]; exact Nat.choose_symm_add.symm
        rw [h2, h3] at h1
        exact h1.symm
      rw [hterm, ← add_mul]
      congr 1
      rw [add_comm ((a + r).choose _), show a + 1 + i = (a + i) + 1 by omega,
        ← Nat.choose_succ_succ']

private lemma ekSum_step_one (r i : ℕ) :
    ∑ m ∈ Finset.range (r + 1), m.choose m * m.choose i =
      (if i = 0 then 1 else 0) + (∑ m ∈ Finset.range r, m.choose m * m.choose i) +
        if i = 0 then 0 else ∑ m ∈ Finset.range r, m.choose m * m.choose (i - 1) := by
  have h1 : ∀ n l, ∑ m ∈ Finset.range n, m.choose m * m.choose l = n.choose (l + 1) := by
    intro n l
    simpa [Nat.add_comm 1 l] using sum_range_choose_mul_choose n (le_rfl : 1 ≤ 1) l
  rw [h1, h1]
  cases i with
  | zero => simp [Nat.add_comm]
  | succ t =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
        Nat.add_sub_cancel, h1]
      rw [Nat.choose_succ_succ' r (t + 1), add_comm]

private lemma ekSum_step_succ (r a i : ℕ) :
    ∑ m ∈ Finset.range (r + 1), (a + 1 + m).choose m * m.choose i =
      (∑ m ∈ Finset.range (r + 1), (a + m).choose m * m.choose i) +
        (∑ m ∈ Finset.range r, (a + 1 + m).choose m * m.choose i) +
        if i = 0 then 0 else ∑ m ∈ Finset.range r, (a + 1 + m).choose m * m.choose (i - 1) := by
  suffices hdiff : (a + 1 + r).choose r * r.choose i =
      (∑ m ∈ Finset.range (r + 1), (a + m).choose m * m.choose i) +
        if i = 0 then 0 else ∑ m ∈ Finset.range r, (a + 1 + m).choose m * m.choose (i - 1) by
    rw [Finset.sum_range_succ _ r, hdiff]
    omega
  cases i with
  | zero =>
      simp only [Nat.choose_zero_right, mul_one, ↓reduceIte, add_zero]
      induction r with
      | zero => simp
      | succ r ih =>
          rw [Finset.sum_range_succ, ← ih,
            show a + 1 + (r + 1) = (a + 1 + r) + 1 by omega,
            show a + (r + 1) = a + 1 + r by omega]
          exact Nat.choose_succ_succ' (a + 1 + r) r
  | succ t =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      induction r with
      | zero => simp
      | succ r ih =>
          calc
            (a + 1 + (r + 1)).choose (r + 1) * (r + 1).choose (t + 1)
                = (a + 1 + r).choose r * (r + 1).choose (t + 1) +
                    (a + (r + 1)).choose (r + 1) * (r + 1).choose (t + 1) := by
                  rw [show a + 1 + (r + 1) = (a + 1 + r) + 1 by omega,
                    Nat.choose_succ_succ' (a + 1 + r) r,
                    show a + (r + 1) = a + 1 + r by omega, add_mul]
            _ = (a + 1 + r).choose r * r.choose (t + 1) +
                  (a + 1 + r).choose r * r.choose t +
                  (a + (r + 1)).choose (r + 1) * (r + 1).choose (t + 1) := by
                have h1 : (a + 1 + r).choose r * (r + 1).choose (t + 1) =
                    (a + 1 + r).choose r * r.choose (t + 1) +
                      (a + 1 + r).choose r * r.choose t :=
                  (congrArg ((a + 1 + r).choose r * ·) (Nat.choose_succ_succ' r t)).trans (by ring)
                rw [h1]
            _ = (∑ m ∈ Finset.range (r + 1), (a + m).choose m * m.choose (t + 1) +
                  ∑ m ∈ Finset.range r, (a + 1 + m).choose m * m.choose t) +
                  (a + 1 + r).choose r * r.choose t +
                  (a + (r + 1)).choose (r + 1) * (r + 1).choose (t + 1) := by rw [ih]
            _ = ∑ m ∈ Finset.range (r + 1 + 1), (a + m).choose m * m.choose (t + 1) +
                  ∑ m ∈ Finset.range (r + 1), (a + 1 + m).choose m * m.choose t := by
                rw [Finset.sum_range_succ (fun m ↦ (a + m).choose m * m.choose (t + 1)) (r + 1),
                  Finset.sum_range_succ (fun m ↦ (a + 1 + m).choose m * m.choose t) r]
                ring

end BinomialIdentities

/-! ### 3. Betti splitting, `d`-linearity, and graded Betti numbers of `(idealOfVars V k) ^ d` -/

section PowersOfVarsBetti

universe u

variable {V k : Type u} [Field k]

attribute [local instance] mvPolynomialGradedAlgebra

/-- Multiplication by a nonzero homogeneous polynomial `u ∈ mvPolynomialGrade V k d` shifts
`polyBetti` of a homogeneous ideal `I` in internal degree by `+d` (`j ↦ j - d`). -/
theorem polyBetti_ofIdealObj_mul_singleton {d : ℤ} {u : MvPolynomial V k}
    (hu : u ∈ mvPolynomialGrade V k d) (hu0 : u ≠ 0) {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (huI : (Ideal.span {u} * I).IsHomogeneous (mvPolynomialGrade V k)) (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj V k (Ideal.span {u} * I) huI) i j =
      polyBetti (ofIdealObj V k I hI) i (j - d) := by
  rw [← polyBetti_of_iso (mulSingletonIsoOfIdeal hu hu0 hI huI), polyBetti_shiftObj]

private theorem polyBetti_ofIdealObj_of_eq_top {W : Type u}
    {J : Ideal (MvPolynomial W k)} (hJ : J.IsHomogeneous (mvPolynomialGrade W k))
    (hJtop : J = ⊤) (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj W k J hJ) i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  let g : ofIdealObj W k J hJ ⟶ GradedModuleCat.regular (𝒜 := mvPolynomialGrade W k) :=
    GradedModuleCat.ofHom J.subtype (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      rw [add_zero, InternalGrading.ofDecomposition_piece]
      exact (GradedModuleCat.mem_ofIdeal_piece_iff _).mp hx)
  have : IsIso g := (GradedModuleCat.isIso_iff_bijective g).mpr
    ⟨Subtype.val_injective, fun y ↦ ⟨⟨y, hJtop.symm ▸ Submodule.mem_top⟩, rfl⟩⟩
  rw [polyBetti_of_iso (asIso g), polyBetti_regular]

private theorem polyBetti_ofIdealObj_of_eq_bot {W : Type u} [Finite W]
    {J : Ideal (MvPolynomial W k)} (hJ : J.IsHomogeneous (mvPolynomialGrade W k))
    (hJbot : J = ⊥) (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj W k J hJ) i j = 0 := by
  have : Subsingleton (ofIdealObj W k J hJ) := ⟨fun x y ↦ Subtype.ext <| by
    have hx0 : x.val = 0 := (Submodule.mem_bot (R := MvPolynomial W k)).mp (hJbot ▸ x.property)
    have hy0 : y.val = 0 := (Submodule.mem_bot (R := MvPolynomial W k)).mp (hJbot ▸ y.property)
    exact hx0.trans hy0.symm⟩
  have hbot : polyReg (ofIdealObj W k J hJ) = ⊥ := (polyReg_eq_bot_iff _).mpr inferInstance
  exact (polyReg_le_withBot_iff _ ⊥).mp hbot.le i j (WithBot.bot_lt_coe _)

private theorem map_rename_equiv_idealOfVars_pow {W₁ W₂ : Type u} (e : W₁ ≃ W₂) (d : ℕ) :
    Ideal.map (MvPolynomial.rename e).toRingHom ((idealOfVars W₁ k) ^ d) =
      (idealOfVars W₂ k) ^ d := by
  rw [Ideal.map_pow]
  congr 1
  exact map_idealOfVars_of_gradedAlgEquiv (MvPolynomial.renameEquiv k e)
    (fun _ _ ↦ renameEquiv_mem_mvPolynomialGrade_iff e)

private theorem polyBetti_idealOfVars_pow_congr_equiv {W₁ W₂ : Type u} (e : W₁ ≃ W₂)
    (d : ℕ) (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj W₂ k ((idealOfVars W₂ k) ^ d)
        (isHomogeneous_idealOfVars_pow W₂ k d)) i j =
      polyBetti (ofIdealObj W₁ k ((idealOfVars W₁ k) ^ d)
        (isHomogeneous_idealOfVars_pow W₁ k d)) i j := by
  have hmap := map_rename_equiv_idealOfVars_pow (k := k) e d
  exact (polyBetti_of_iso (eqToIso (by congr 1; exact hmap.symm)) i j).trans
    (polyBetti_ofIdealObj_renameEquiv e ((idealOfVars W₁ k) ^ d)
      (isHomogeneous_idealOfVars_pow W₁ k d) i j)

private theorem isBettiSplitting_option_of_prev_linear {W : Type u} [Finite W]
    {d : ℕ} (hd : 1 ≤ d)
    (hprev : ∀ (i : ℕ) (j : ℤ),
      polyBetti (ofIdealObj (Option W) k
          (Ideal.span {MvPolynomial.X (none : Option W)} * (idealOfVars (Option W) k) ^ (d - 1))
          ((isHomogeneous_span_X (none : Option W)).mul
            (isHomogeneous_idealOfVars_pow (Option W) k (d - 1)))) i j ≠ 0 →
        j = (d : ℤ) + i) :
    IsBettiSplitting ((idealOfVars (Option W) k) ^ d)
      (Ideal.span {MvPolynomial.X (none : Option W)} * (idealOfVars (Option W) k) ^ (d - 1))
      (Ideal.map (MvPolynomial.rename Option.some).toRingHom ((idealOfVars W k) ^ d))
      (isHomogeneous_idealOfVars_pow (Option W) k d)
      ((isHomogeneous_span_X (none : Option W)).mul
        (isHomogeneous_idealOfVars_pow (Option W) k (d - 1)))
      (isHomogeneous_map_rename Option.some (isHomogeneous_idealOfVars_pow W k d)) := by
  let x : MvPolynomial (Option W) k := MvPolynomial.X none
  let J₁ : Ideal (MvPolynomial (Option W) k) :=
    Ideal.span {x} * (idealOfVars (Option W) k) ^ (d - 1)
  let K₁ : Ideal (MvPolynomial (Option W) k) :=
    Ideal.map (MvPolynomial.rename Option.some).toRingHom ((idealOfVars W k) ^ d)
  have hJ₁ : J₁.IsHomogeneous (mvPolynomialGrade (Option W) k) :=
    (isHomogeneous_span_X (none : Option W)).mul
      (isHomogeneous_idealOfVars_pow (Option W) k (d - 1))
  have hK₁ : K₁.IsHomogeneous (mvPolynomialGrade (Option W) k) :=
    isHomogeneous_map_rename Option.some (isHomogeneous_idealOfVars_pow W k d)
  have hIeq : (idealOfVars (Option W) k) ^ d = J₁ ⊔ K₁ := by
    rw [idealOfVars_option_pow_eq_sup W k hd,
      ← map_rename_some_idealOfVars_pow W k d, sup_comm]
  have hinf : J₁ ⊓ K₁ = Ideal.span {x} * K₁ :=
    span_X_none_mul_idealOfVars_pow_inf_map_pow W k hd
  have hJK_le_pow : J₁ ⊓ K₁ ≤ (idealOfVars (Option W) k) ^ (d + 1) := by
    rw [hinf]
    dsimp only [K₁]
    rw [map_rename_some_idealOfVars_pow W k d, pow_succ']
    refine Ideal.mul_mono ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.subset_span (Set.mem_range_self none)
    · have hJ0_le : Ideal.map (MvPolynomial.rename Option.some).toRingHom (idealOfVars W k) ≤
          idealOfVars (Option W) k := by
        rw [idealOfVars_option_eq_sup W k]; exact le_sup_left
      exact Ideal.pow_right_mono hJ0_le d
  have hJKlow : ∀ p ≤ (d : ℤ),
      (ofIdealObj (Option W) k (J₁ ⊓ K₁) (hJ₁.inf hK₁)).grading.piece p = ⊥ :=
    fun p hp ↦ (Submodule.eq_bot_iff _).mpr fun y hy ↦ Subtype.ext <| by
      have hym : y.val ∈ mvPolynomialGrade (Option W) k p :=
        (GradedModuleCat.mem_ofIdeal_piece_iff (hJ₁.inf hK₁)).mp hy
      let y' : ↥((idealOfVars (Option W) k) ^ (d + 1)) := ⟨y.val, hJK_le_pow y.property⟩
      have hy' : y' ∈
          (ofIdealObj (Option W) k ((idealOfVars (Option W) k) ^ (d + 1))
            (isHomogeneous_idealOfVars_pow (Option W) k (d + 1))).grading.piece p :=
        (GradedModuleCat.mem_ofIdeal_piece_iff _).mpr hym
      have hbot := idealOfVars_pow_piece_eq_bot_of_lt (V := Option W) (k := k) (d := d + 1)
        (p := p) (by push_cast; omega)
      have hy'0 : y' = 0 := (Submodule.eq_bot_iff _).mp hbot y' hy'
      simpa [y'] using congrArg (fun z : ↥((idealOfVars (Option W) k) ^ (d + 1)) ↦ z.val) hy'0
  exact isBettiSplitting_of_linear_of_le_mul_var
    (isHomogeneous_idealOfVars_pow (Option W) k d) hJ₁ hK₁ hIeq hprev hJKlow
    zero_lt_one (X_mem_mvPolynomialGrade_one (Option W) k none) (MvPolynomial.X_ne_zero none)
    hinf.le

private theorem polyBetti_option_inf_idealOfVars_pow {U : Type u} [Finite U] {d : ℕ}
    (hd : 1 ≤ d) (n : ℕ) (q : ℤ) :
    polyBetti (ofIdealObj (Option U) k
        ((Ideal.span {MvPolynomial.X (none : Option U)} *
          (idealOfVars (Option U) k) ^ (d - 1)) ⊓
          Ideal.map (MvPolynomial.rename Option.some).toRingHom ((idealOfVars U k) ^ d))
        (((isHomogeneous_span_X (none : Option U)).mul
          (isHomogeneous_idealOfVars_pow (Option U) k (d - 1))).inf
          (isHomogeneous_map_rename Option.some (isHomogeneous_idealOfVars_pow U k d))))
        n q =
      polyBetti (ofIdealObj U k ((idealOfVars U k) ^ d)
        (isHomogeneous_idealOfVars_pow U k d)) n (q - 1) := by
  let hK := isHomogeneous_map_rename Option.some (isHomogeneous_idealOfVars_pow U k d)
  let hmul := (isHomogeneous_span_X (none : Option U)).mul hK
  have hinf_eq := span_X_none_mul_idealOfVars_pow_inf_map_pow U k hd
  have hiso : ofIdealObj (Option U) k
      ((Ideal.span {MvPolynomial.X (none : Option U)} *
        (idealOfVars (Option U) k) ^ (d - 1)) ⊓
        Ideal.map (MvPolynomial.rename Option.some).toRingHom ((idealOfVars U k) ^ d))
      (((isHomogeneous_span_X (none : Option U)).mul
        (isHomogeneous_idealOfVars_pow (Option U) k (d - 1))).inf hK) ≅
    ofIdealObj (Option U) k
      (Ideal.span {MvPolynomial.X (none : Option U)} *
        Ideal.map (MvPolynomial.rename Option.some).toRingHom ((idealOfVars U k) ^ d))
      hmul := eqToIso (by congr 1)
  refine (polyBetti_of_iso hiso n q).trans ?_
  rw [polyBetti_ofIdealObj_mul_singleton
    (X_mem_mvPolynomialGrade_one (Option U) k none) (MvPolynomial.X_ne_zero none) hK hmul,
    polyBetti_ofIdealObj_rename_some ((idealOfVars U k) ^ d)
      (isHomogeneous_idealOfVars_pow U k d)]

private theorem idealOfVars_pow_one_linear_and_sum {W : Type u} [Fintype W] (i : ℕ) :
    (∀ (j : ℤ), j ≠ ((1 : ℕ) : ℤ) + i →
      polyBetti (ofIdealObj W k ((idealOfVars W k) ^ 1)
        (isHomogeneous_idealOfVars_pow W k 1)) i j = 0) ∧
    polyBetti (ofIdealObj W k ((idealOfVars W k) ^ 1)
        (isHomogeneous_idealOfVars_pow W k 1)) i (((1 : ℕ) : ℤ) + i) =
      ∑ l ∈ Finset.range (Fintype.card W), l.choose l * l.choose i := by
  suffices hcard : ∀ (r : ℕ) {W : Type u} [Fintype W], Fintype.card W = r → ∀ (i : ℕ),
      (∀ (j : ℤ), j ≠ ((1 : ℕ) : ℤ) + i →
        polyBetti (ofIdealObj W k ((idealOfVars W k) ^ 1)
          (isHomogeneous_idealOfVars_pow W k 1)) i j = 0) ∧
      polyBetti (ofIdealObj W k ((idealOfVars W k) ^ 1)
          (isHomogeneous_idealOfVars_pow W k 1)) i (((1 : ℕ) : ℤ) + i) =
        ∑ l ∈ Finset.range r, l.choose l * l.choose i from hcard (Fintype.card W) rfl i
  intro r
  induction r with
  | zero =>
      intro W _ hr0 i
      have : IsEmpty W := Fintype.card_eq_zero_iff.mp hr0
      have hbot : (idealOfVars W k) ^ 1 = ⊥ := by
        rw [pow_one, idealOfVars_eq_bot_of_isEmpty W k]
      refine ⟨fun j _ ↦ polyBetti_ofIdealObj_of_eq_bot _ hbot i j, ?_⟩
      rw [polyBetti_ofIdealObj_of_eq_bot _ hbot, Finset.range_zero, Finset.sum_empty]
  | succ r ih_r =>
      intro W _ hr_succ i
      let U : Type u := ULift.{u} (Fin r)
      have hcardU : Fintype.card U = r := by simp [U]
      have hcardOpt : Fintype.card (Option U) = Fintype.card W := by
        rw [Fintype.card_option, hcardU, hr_succ]
      let e : Option U ≃ W := Fintype.equivOfCardEq hcardOpt
      have htop0 : (idealOfVars (Option U) k) ^ (1 - 1) = ⊤ := by simp
      have hJ1_betti : ∀ (n : ℕ) (q : ℤ),
          polyBetti (ofIdealObj (Option U) k
            (Ideal.span {MvPolynomial.X (none : Option U)} *
              (idealOfVars (Option U) k) ^ (1 - 1))
            ((isHomogeneous_span_X (none : Option U)).mul
              (isHomogeneous_idealOfVars_pow (Option U) k (1 - 1)))) n q =
          if n = 0 ∧ q = 1 then 1 else 0 := fun n q ↦ by
        rw [polyBetti_ofIdealObj_mul_singleton (X_mem_mvPolynomialGrade_one (Option U) k none)
          (MvPolynomial.X_ne_zero none) (isHomogeneous_idealOfVars_pow (Option U) k (1 - 1)),
          polyBetti_ofIdealObj_of_eq_top _ htop0]
        by_cases hnq : n = 0 ∧ q = 1
        · rcases hnq with ⟨rfl, rfl⟩; simp
        · have hnq' : ¬ (n = 0 ∧ q - 1 = 0) := fun ⟨h1, h2⟩ ↦ hnq ⟨h1, by omega⟩
          simp [hnq, hnq']
      have hsplit := isBettiSplitting_option_of_prev_linear (W := U) (k := k) (le_rfl : 1 ≤ 1)
        (fun n q hne ↦ by
          rw [hJ1_betti] at hne
          split_ifs at hne with hnq
          · rcases hnq with ⟨rfl, rfl⟩; simp
          · exact (hne rfl).elim)
      have hK_betti := polyBetti_ofIdealObj_rename_some ((idealOfVars U k) ^ 1)
        (isHomogeneous_idealOfVars_pow U k 1)
      constructor
      · intro j hj
        rw [polyBetti_idealOfVars_pow_congr_equiv e 1 i j, hsplit.2 i j, hJ1_betti, hK_betti,
          (ih_r hcardU i).1 j hj]
        have hnot01 : ¬ (i = 0 ∧ j = 1) := fun ⟨hi0, hj1⟩ ↦ hj (by subst hi0 hj1; simp)
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot01 h).elim]
        split_ifs with hi0
        · rfl
        · rw [polyBetti_option_inf_idealOfVars_pow (le_rfl : 1 ≤ 1),
            (ih_r hcardU (i - 1)).1 (j - 1) (by omega)]
      · rw [polyBetti_idealOfVars_pow_congr_equiv e 1 i (((1 : ℕ) : ℤ) + i),
          hsplit.2 i (((1 : ℕ) : ℤ) + i), hJ1_betti, hK_betti, (ih_r hcardU i).2,
          ekSum_step_one r i]
        have hcond : (i = 0 ∧ (((1 : ℕ) : ℤ) + i) = 1) ↔ i = 0 :=
          ⟨fun h ↦ h.1, fun h ↦ ⟨h, by subst h; simp⟩⟩
        simp only [hcond]
        congr 1
        split_ifs with hi0
        · rfl
        · rw [polyBetti_option_inf_idealOfVars_pow (le_rfl : 1 ≤ 1)]
          have hshift : (((1 : ℕ) : ℤ) + i) - 1 =
              ((1 : ℕ) : ℤ) + ((i - 1 : ℕ) : ℤ) := by omega
          rw [hshift, (ih_r hcardU (i - 1)).2]

private theorem idealOfVars_pow_linear_and_sum :
    ∀ (m : ℕ) {W : Type u} [Fintype W] (i : ℕ),
      (∀ (j : ℤ), j ≠ ((m + 1 : ℕ) : ℤ) + i →
        polyBetti (ofIdealObj W k ((idealOfVars W k) ^ (m + 1))
          (isHomogeneous_idealOfVars_pow W k (m + 1))) i j = 0) ∧
      polyBetti (ofIdealObj W k ((idealOfVars W k) ^ (m + 1))
          (isHomogeneous_idealOfVars_pow W k (m + 1))) i (((m + 1 : ℕ) : ℤ) + i) =
        ∑ l ∈ Finset.range (Fintype.card W), (m + l).choose l * l.choose i
  | 0, _, _, i => by simpa only [zero_add] using idealOfVars_pow_one_linear_and_sum (k := k) i
  | a + 1, W, _, i => by
      have ih_m := fun {W' : Type u} [Fintype W'] (n : ℕ) ↦
        idealOfVars_pow_linear_and_sum a (W := W') n
      have hsplit_all : ∀ {V' : Type u} [Fintype V'],
          IsBettiSplitting ((idealOfVars (Option V') k) ^ (a + 2))
            (Ideal.span {MvPolynomial.X (none : Option V')} *
              (idealOfVars (Option V') k) ^ (a + 1))
            (Ideal.map (MvPolynomial.rename Option.some).toRingHom ((idealOfVars V' k) ^ (a + 2)))
            (isHomogeneous_idealOfVars_pow (Option V') k (a + 2))
            ((isHomogeneous_span_X (none : Option V')).mul
              (isHomogeneous_idealOfVars_pow (Option V') k (a + 1)))
            (isHomogeneous_map_rename Option.some
              (isHomogeneous_idealOfVars_pow V' k (a + 2))) := by
        intro V' _
        refine isBettiSplitting_option_of_prev_linear (W := V') (k := k) (d := a + 2)
          (by omega) fun n q hne ↦ ?_
        have hne' : polyBetti (ofIdealObj (Option V') k
            (Ideal.span {MvPolynomial.X (none : Option V')} *
              (idealOfVars (Option V') k) ^ (a + 1))
            ((isHomogeneous_span_X (none : Option V')).mul
              (isHomogeneous_idealOfVars_pow (Option V') k (a + 1)))) n q ≠ 0 := hne
        rw [polyBetti_ofIdealObj_mul_singleton
          (X_mem_mvPolynomialGrade_one (Option V') k none) (MvPolynomial.X_ne_zero none)
          (isHomogeneous_idealOfVars_pow (Option V') k (a + 1))] at hne'
        by_contra hqne
        exact hne' ((ih_m (W' := Option V') n).1 (q - 1) (by push_cast at hqne ⊢; omega))
      suffices hcard : ∀ (r : ℕ) {W' : Type u} [Fintype W'], Fintype.card W' = r → ∀ (n : ℕ),
          (∀ (j : ℤ), j ≠ ((a + 2 : ℕ) : ℤ) + n →
            polyBetti (ofIdealObj W' k ((idealOfVars W' k) ^ (a + 2))
              (isHomogeneous_idealOfVars_pow W' k (a + 2))) n j = 0) ∧
          polyBetti (ofIdealObj W' k ((idealOfVars W' k) ^ (a + 2))
              (isHomogeneous_idealOfVars_pow W' k (a + 2))) n (((a + 2 : ℕ) : ℤ) + n) =
            ∑ l ∈ Finset.range r, (a + 1 + l).choose l * l.choose n from
        hcard (Fintype.card W) rfl i
      intro r
      induction r with
      | zero =>
          intro W' _ hr0 n
          have : IsEmpty W' := Fintype.card_eq_zero_iff.mp hr0
          have hbot : (idealOfVars W' k) ^ (a + 2) = ⊥ := by
            rw [idealOfVars_eq_bot_of_isEmpty W' k, pow_succ, Ideal.mul_bot]
          refine ⟨fun j _ ↦ polyBetti_ofIdealObj_of_eq_bot _ hbot n j, ?_⟩
          rw [polyBetti_ofIdealObj_of_eq_bot _ hbot, Finset.range_zero, Finset.sum_empty]
      | succ r ih_r =>
          intro W' _ hr_succ n
          let U : Type u := ULift.{u} (Fin r)
          have hcardU : Fintype.card U = r := by simp [U]
          have hcardOptU : Fintype.card (Option U) = r + 1 := by simp [hcardU]
          let e : Option U ≃ W' := Fintype.equivOfCardEq (hcardOptU.trans hr_succ.symm)
          have hsplit := hsplit_all (V' := U)
          have hJ_betti := polyBetti_ofIdealObj_mul_singleton
            (X_mem_mvPolynomialGrade_one (Option U) k none) (MvPolynomial.X_ne_zero none)
            (isHomogeneous_idealOfVars_pow (Option U) k (a + 1))
            ((isHomogeneous_span_X (none : Option U)).mul
              (isHomogeneous_idealOfVars_pow (Option U) k (a + 1)))
          have hK_betti := polyBetti_ofIdealObj_rename_some ((idealOfVars U k) ^ (a + 2))
            (isHomogeneous_idealOfVars_pow U k (a + 2))
          have hinf_betti : ∀ (m : ℕ) (q : ℤ),
              polyBetti (ofIdealObj (Option U) k
                ((Ideal.span {MvPolynomial.X (none : Option U)} *
                  (idealOfVars (Option U) k) ^ (a + 1)) ⊓
                  Ideal.map (MvPolynomial.rename Option.some).toRingHom
                    ((idealOfVars U k) ^ (a + 2)))
                (((isHomogeneous_span_X (none : Option U)).mul
                  (isHomogeneous_idealOfVars_pow (Option U) k (a + 1))).inf
                  (isHomogeneous_map_rename Option.some
                    (isHomogeneous_idealOfVars_pow U k (a + 2))))) m q =
              polyBetti (ofIdealObj U k ((idealOfVars U k) ^ (a + 2))
                (isHomogeneous_idealOfVars_pow U k (a + 2))) m (q - 1) :=
            polyBetti_option_inf_idealOfVars_pow (d := a + 2) (by omega)
          constructor
          · intro j hj
            rw [polyBetti_idealOfVars_pow_congr_equiv e (a + 2) n j, hsplit.2 n j, hJ_betti,
              (ih_m (W' := Option U) n).1 (j - 1) (by push_cast at hj ⊢; omega),
              hK_betti, (ih_r hcardU n).1 j hj]
            split_ifs with hn0
            · rfl
            · rw [hinf_betti, (ih_r hcardU (n - 1)).1 (j - 1) (by push_cast at hj ⊢; omega)]
          · rw [polyBetti_idealOfVars_pow_congr_equiv e (a + 2) n (((a + 2 : ℕ) : ℤ) + n),
              hsplit.2 n (((a + 2 : ℕ) : ℤ) + n), hJ_betti]
            have hj_prev : (((a + 2 : ℕ) : ℤ) + n) - 1 = ((a + 1 : ℕ) : ℤ) + n := by
              push_cast; omega
            rw [hj_prev, (ih_m (W' := Option U) n).2, hcardOptU, hK_betti, (ih_r hcardU n).2,
              ekSum_step_succ r a n]
            congr 1
            split_ifs with hn0
            · rfl
            · rw [hinf_betti]
              have hshift : (((a + 2 : ℕ) : ℤ) + n) - 1 =
                  ((a + 2 : ℕ) : ℤ) + ((n - 1 : ℕ) : ℤ) := by
                push_cast; omega
              rw [hshift, (ih_r hcardU (n - 1)).2]

/-- **`d`-linearity of `(idealOfVars V k) ^ d`**: over a field `k` and finite variable type `V`,
for `1 ≤ d` and `j ≠ (d : ℤ) + i`, the graded Betti number of `(idealOfVars V k) ^ d` at `(i, j)`
vanishes. -/
theorem polyBetti_ofIdealObj_idealOfVars_pow_eq_zero_of_ne [Finite V] {d : ℕ} (hd : 1 ≤ d)
    {i : ℕ} {j : ℤ} (hj : j ≠ (d : ℤ) + i) :
    polyBetti (ofIdealObj V k ((idealOfVars V k) ^ d) (isHomogeneous_idealOfVars_pow V k d))
        i j = 0 := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  exact (idealOfVars_pow_linear_and_sum (k := k) m i).1 j hj

/-- Contrapositive `d`-linearity of `(idealOfVars V k) ^ d` over a field `k` and finite variable
type `V`: for `1 ≤ d`, any nonzero Betti entry sits on the `d`-strand `j = (d : ℤ) + i`. -/
theorem eq_add_of_polyBetti_ofIdealObj_idealOfVars_pow_ne_zero [Finite V] {d : ℕ} (hd : 1 ≤ d)
    {i : ℕ} {j : ℤ}
    (hne : polyBetti (ofIdealObj V k ((idealOfVars V k) ^ d)
        (isHomogeneous_idealOfVars_pow V k d)) i j ≠ 0) :
    j = (d : ℤ) + i :=
  by_contra fun hj ↦ hne (polyBetti_ofIdealObj_idealOfVars_pow_eq_zero_of_ne hd hj)

/-- **Francisco–Hà–Van Tuyl Betti splitting for `(idealOfVars (Option V) k) ^ d`**: over a field
`k` and finite variable type `V`, for any `1 ≤ d`, decomposing `(idealOfVars (Option V) k) ^ d`
into `Ideal.span {X none} * (idealOfVars (Option V) k) ^ (d - 1)` and the `Option.some`-extension
of `(idealOfVars V k) ^ d` is a Betti splitting. -/
theorem isBettiSplitting_idealOfVars_pow_option [Finite V] {d : ℕ} (hd : 1 ≤ d) :
    IsBettiSplitting ((idealOfVars (Option V) k) ^ d)
      (Ideal.span {MvPolynomial.X (none : Option V)} * (idealOfVars (Option V) k) ^ (d - 1))
      (Ideal.map (MvPolynomial.rename Option.some).toRingHom ((idealOfVars V k) ^ d))
      (isHomogeneous_idealOfVars_pow (Option V) k d)
      ((isHomogeneous_span_X (none : Option V)).mul
        (isHomogeneous_idealOfVars_pow (Option V) k (d - 1)))
      (isHomogeneous_map_rename Option.some (isHomogeneous_idealOfVars_pow V k d)) := by
  refine isBettiSplitting_option_of_prev_linear (W := V) (k := k) hd fun i j hne ↦ ?_
  rw [polyBetti_ofIdealObj_mul_singleton (X_mem_mvPolynomialGrade_one (Option V) k none)
    (MvPolynomial.X_ne_zero none) (isHomogeneous_idealOfVars_pow (Option V) k (d - 1))] at hne
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [polyBetti_ofIdealObj_of_eq_top _
      (by simp : (idealOfVars (Option V) k) ^ (1 - 1) = ⊤)] at hne
    split_ifs at hne with hij
    · rcases hij with ⟨rfl, hj1⟩; omega
    · exact (hne rfl).elim
  · have hlin := eq_add_of_polyBetti_ofIdealObj_idealOfVars_pow_ne_zero
      (V := Option V) (k := k) (d := d - 1) (by omega) hne
    omega

/-- Over a field `k` and an empty variable type `V`, all graded Betti numbers of
`(idealOfVars V k) ^ d` (`1 ≤ d`) vanish. -/
theorem polyBetti_ofIdealObj_idealOfVars_pow_of_isEmpty [IsEmpty V] {d : ℕ} (hd : 1 ≤ d)
    (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj V k ((idealOfVars V k) ^ d) (isHomogeneous_idealOfVars_pow V k d))
        i j = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  have hbot : (idealOfVars V k) ^ (m + 1) = ⊥ := by
    rw [idealOfVars_eq_bot_of_isEmpty V k, pow_succ, Ideal.mul_bot]
  exact polyBetti_ofIdealObj_of_eq_bot _ hbot i j

/-- **Eliahou–Kervaire sum formula for `polyBetti` of `(idealOfVars V k) ^ d`**: over a field `k`
and `[Fintype V]`, for `1 ≤ d` and `i : ℕ`, the strand Betti number at `(i, d + i)` equals
`∑ m ∈ Finset.range (Fintype.card V), (d - 1 + m).choose m * m.choose i`. -/
theorem polyBetti_ofIdealObj_idealOfVars_pow_eq_sum [Fintype V] {d : ℕ} (hd : 1 ≤ d) (i : ℕ) :
    polyBetti (ofIdealObj V k ((idealOfVars V k) ^ d) (isHomogeneous_idealOfVars_pow V k d))
        i ((d : ℤ) + i) =
      ∑ m ∈ Finset.range (Fintype.card V), (d - 1 + m).choose m * m.choose i := by
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  simpa only [Nat.add_sub_cancel] using (idealOfVars_pow_linear_and_sum (k := k) a i).2

/-- **Closed-form binomial formula for `polyBetti` of `(idealOfVars V k) ^ d`**: over a field `k`
and `[Fintype V]`, for `1 ≤ d` and `i : ℕ`, the strand Betti number at `(i, d + i)` equals
`(d + Fintype.card V - 1).choose (d + i) * (d + i - 1).choose i`. -/
theorem polyBetti_ofIdealObj_idealOfVars_pow [Fintype V] {d : ℕ} (hd : 1 ≤ d) (i : ℕ) :
    polyBetti (ofIdealObj V k ((idealOfVars V k) ^ d) (isHomogeneous_idealOfVars_pow V k d))
        i ((d : ℤ) + i) =
      (d + Fintype.card V - 1).choose (d + i) * (d + i - 1).choose i := by
  rw [polyBetti_ofIdealObj_idealOfVars_pow_eq_sum hd i,
    sum_range_choose_mul_choose (Fintype.card V) hd i]

/-- Full bigraded Betti table of `(idealOfVars V k) ^ d` (`1 ≤ d`) over a field `k` and
`[Fintype V]` across all `(i : ℕ)` and `(j : ℤ)`. -/
theorem polyBetti_ofIdealObj_idealOfVars_pow_ite [Fintype V] {d : ℕ} (hd : 1 ≤ d)
    (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj V k ((idealOfVars V k) ^ d) (isHomogeneous_idealOfVars_pow V k d))
        i j =
      if j = (d : ℤ) + i then
        (d + Fintype.card V - 1).choose (d + i) * (d + i - 1).choose i
      else 0 := by
  split_ifs with hj
  · subst hj; exact polyBetti_ofIdealObj_idealOfVars_pow hd i
  · exact polyBetti_ofIdealObj_idealOfVars_pow_eq_zero_of_ne hd hj

/-! ### 4. Quotient Betti numbers, Castelnuovo–Mumford regularity, and projective dimension -/

/-- Homological degree-`0` Betti numbers of `MvPolynomial V k ⧸ (idealOfVars V k) ^ d` (`1 ≤ d`)
over a field `k` and finite variable type `V`. -/
theorem polyBetti_quotientIdealObj_idealOfVars_pow_zero [Finite V] {d : ℕ} (hd : 1 ≤ d)
    (j : ℤ) :
    polyBetti (quotientIdealObj V k ((idealOfVars V k) ^ d)
        (isHomogeneous_idealOfVars_pow V k d)) 0 j =
      if j = 0 then 1 else 0 := by
  let I := (idealOfVars V k) ^ d
  let hI := isHomogeneous_idealOfVars_pow V k d
  let S := idealShortComplex I hI
  have hS : S.ShortExact := idealShortComplex_shortExact I hI
  have : Module.Finite (MvPolynomial V k) S.X₁ :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) ↥I)
  have : Module.Finite (MvPolynomial V k) S.X₂ :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k))
  have : Module.Finite (MvPolynomial V k) S.X₃ :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ I))
  let Y := ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ j).functor.obj
    (mvPolynomialResidueObj V k)
  let gMap : Ext.{u} S.X₃ Y 0 →ₗ[k] Ext.{u} S.X₂ Y 0 :=
    Ext.precompOfLinear (Ext.mk₀ S.g) k Y (zero_add 0)
  have hg_inj : Function.Injective gMap := by
    have := hS.epi_g
    exact Ext.precomp_mk₀_injective_of_epi Y S.g
  have hg_surj : Function.Surjective gMap := fun x₂ ↦ by
    refine Ext.contravariant_sequence_exact₂ hS Y x₂ ?_
    by_cases hj0 : j = 0
    · subst hj0
      have h0 : polyBetti S.X₁ 0 0 = 0 :=
        polyBetti_ofIdealObj_idealOfVars_pow_eq_zero_of_ne hd (by omega)
      have : Subsingleton (Ext.{u} S.X₁ Y 0) := (polyBetti_eq_zero_iff S.X₁ 0 0).mp h0
      exact Subsingleton.elim _ 0
    · have h0 : polyBetti S.X₂ 0 j = 0 := by
        simpa [hj0] using polyBetti_regular (V := V) (k := k) 0 j
      have : Subsingleton (Ext.{u} S.X₂ Y 0) := (polyBetti_eq_zero_iff S.X₂ 0 j).mp h0
      rw [Subsingleton.elim x₂ 0, Ext.comp_zero]
  exact (polyBetti_def S.X₃ 0 j).trans <|
    ((LinearEquiv.ofBijective gMap ⟨hg_inj, hg_surj⟩).finrank_eq).trans <|
      (polyBetti_def S.X₂ 0 j).symm.trans <|
        by simpa using polyBetti_regular (V := V) (k := k) 0 j

/-- Closed-form positive-degree Betti numbers of `MvPolynomial V k ⧸ (idealOfVars V k) ^ d`
(`1 ≤ d`) over a field `k` and `[Fintype V]` along the `(d - 1)`-strand
`j = (d : ℤ) + i = ((d : ℤ) - 1) + (i + 1)`. -/
theorem polyBetti_quotientIdealObj_idealOfVars_pow_succ [Fintype V] {d : ℕ} (hd : 1 ≤ d)
    (i : ℕ) :
    polyBetti (quotientIdealObj V k ((idealOfVars V k) ^ d)
        (isHomogeneous_idealOfVars_pow V k d)) (i + 1) ((d : ℤ) + i) =
      (d + Fintype.card V - 1).choose (d + i) * (d + i - 1).choose i := by
  rw [← polyBetti_ofIdealObj_eq_succ_quotient (isHomogeneous_idealOfVars_pow V k d)
      (idealOfVars_pow_ne_top hd),
    polyBetti_ofIdealObj_idealOfVars_pow hd i]

/-- Eliahou–Kervaire sum formula for positive-degree Betti numbers of
`MvPolynomial V k ⧸ (idealOfVars V k) ^ d` (`1 ≤ d`) over a field `k` and `[Fintype V]`. -/
theorem polyBetti_quotientIdealObj_idealOfVars_pow_succ_eq_sum [Fintype V] {d : ℕ} (hd : 1 ≤ d)
    (i : ℕ) :
    polyBetti (quotientIdealObj V k ((idealOfVars V k) ^ d)
        (isHomogeneous_idealOfVars_pow V k d)) (i + 1) ((d : ℤ) + i) =
      ∑ m ∈ Finset.range (Fintype.card V), (d - 1 + m).choose m * m.choose i := by
  rw [← polyBetti_ofIdealObj_eq_succ_quotient (isHomogeneous_idealOfVars_pow V k d)
      (idealOfVars_pow_ne_top hd),
    polyBetti_ofIdealObj_idealOfVars_pow_eq_sum hd i]

/-- Off-strand vanishing in positive homological degree `i + 1` for
`MvPolynomial V k ⧸ (idealOfVars V k) ^ d` (`1 ≤ d`) over a field `k` and finite variable type
`V`. -/
theorem polyBetti_quotientIdealObj_idealOfVars_pow_succ_eq_zero_of_ne [Finite V]
    {d : ℕ} (hd : 1 ≤ d) {i : ℕ} {j : ℤ} (hj : j ≠ (d : ℤ) + i) :
    polyBetti (quotientIdealObj V k ((idealOfVars V k) ^ d)
        (isHomogeneous_idealOfVars_pow V k d)) (i + 1) j = 0 := by
  rw [← polyBetti_ofIdealObj_eq_succ_quotient (isHomogeneous_idealOfVars_pow V k d)
      (idealOfVars_pow_ne_top hd),
    polyBetti_ofIdealObj_idealOfVars_pow_eq_zero_of_ne hd hj]

/-- Complete bigraded Betti table of `MvPolynomial V k ⧸ (idealOfVars V k) ^ d` (`1 ≤ d`) over a
field `k` and `[Fintype V]` across all `(i : ℕ)` and `(j : ℤ)`. -/
theorem polyBetti_quotientIdealObj_idealOfVars_pow [Fintype V] {d : ℕ} (hd : 1 ≤ d)
    (i : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj V k ((idealOfVars V k) ^ d)
        (isHomogeneous_idealOfVars_pow V k d)) i j =
      if i = 0 then
        if j = 0 then 1 else 0
      else if j = (d : ℤ) - 1 + i then
        (d + Fintype.card V - 1).choose (d + i - 1) * (d + i - 2).choose (i - 1)
      else 0 := by
  cases i with
  | zero =>
      simpa only [↓reduceIte] using polyBetti_quotientIdealObj_idealOfVars_pow_zero (k := k) hd j
  | succ m =>
      have hj_iff : j = (d : ℤ) - 1 + ((m + 1 : ℕ) : ℤ) ↔ j = (d : ℤ) + m := by omega
      have hsub1 : d + (m + 1) - 1 = d + m := by omega
      have hsub2 : d + (m + 1) - 2 = d + m - 1 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        hj_iff, hsub1, hsub2]
      split_ifs with hj
      · subst hj; exact polyBetti_quotientIdealObj_idealOfVars_pow_succ hd m
      · exact polyBetti_quotientIdealObj_idealOfVars_pow_succ_eq_zero_of_ne hd hj

/-- **Castelnuovo–Mumford regularity of `(idealOfVars V k) ^ d`**: over a field `k` and nonempty
finite variable type `V`, for `1 ≤ d`, `polyReg ((idealOfVars V k) ^ d) = d`. -/
theorem polyReg_ofIdealObj_idealOfVars_pow [Finite V] [Nonempty V] {d : ℕ} (hd : 1 ≤ d) :
    polyReg (ofIdealObj V k ((idealOfVars V k) ^ d) (isHomogeneous_idealOfVars_pow V k d)) =
      ((d : ℤ) : WithBot ℤ) := by
  have : Fintype V := Fintype.ofFinite V
  refine le_antisymm
    ((polyReg_le_iff _ (d : ℤ)).mpr fun i j hij ↦
      polyBetti_ofIdealObj_idealOfVars_pow_eq_zero_of_ne hd (by omega)) ?_
  have hpos_card : 1 ≤ Fintype.card V := Fintype.card_pos
  have hne : polyBetti (ofIdealObj V k ((idealOfVars V k) ^ d)
      (isHomogeneous_idealOfVars_pow V k d)) 0 ((d : ℤ) + (0 : ℕ)) ≠ 0 := by
    rw [polyBetti_ofIdealObj_idealOfVars_pow hd 0, Nat.add_zero, Nat.choose_zero_right, mul_one]
    exact Nat.ne_of_gt (Nat.choose_pos (by omega))
  simpa using le_polyReg_of_polyBetti_ne_zero hne

/-- **Castelnuovo–Mumford regularity of the quotient by `(idealOfVars V k) ^ d`**: over a field `k`
and nonempty finite variable type `V`, for `1 ≤ d`,
`polyReg (MvPolynomial V k ⧸ (idealOfVars V k) ^ d) = d - 1`. -/
theorem polyReg_quotientIdealObj_idealOfVars_pow [Finite V] [Nonempty V] {d : ℕ} (hd : 1 ≤ d) :
    polyReg (quotientIdealObj V k ((idealOfVars V k) ^ d)
        (isHomogeneous_idealOfVars_pow V k d)) =
      (((d : ℤ) - 1 : ℤ) : WithBot ℤ) := by
  have hadd := polyReg_quotientIdealObj_add_one (isHomogeneous_idealOfVars_pow V k d)
    (idealOfVars_pow_ne_bot d) (idealOfVars_pow_ne_top hd)
  rw [polyReg_ofIdealObj_idealOfVars_pow hd] at hadd
  cases hq : polyReg (quotientIdealObj V k ((idealOfVars V k) ^ d)
      (isHomogeneous_idealOfVars_pow V k d)) with
  | bot => rw [hq, WithBot.bot_add] at hadd; exact absurd hadd WithBot.bot_ne_coe
  | coe c =>
      rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at hadd
      exact WithBot.coe_eq_coe.mpr (by omega)

/-- **Projective dimension of `(idealOfVars V k) ^ d`**: over a field `k` and nonempty
`[Fintype V]`, for `1 ≤ d`, `polyPd ((idealOfVars V k) ^ d) = Fintype.card V - 1`. -/
theorem polyPd_ofIdealObj_idealOfVars_pow [Fintype V] [Nonempty V] {d : ℕ} (hd : 1 ≤ d) :
    polyPd (ofIdealObj V k ((idealOfVars V k) ^ d) (isHomogeneous_idealOfVars_pow V k d)) =
      ((Fintype.card V - 1 : ℕ) : WithBot ℕ) := by
  have hr : 1 ≤ Fintype.card V := Fintype.card_pos
  refine le_antisymm ((polyPd_le_iff _ (Fintype.card V - 1)).mpr fun i hi j ↦ ?_) ?_
  · rw [polyBetti_ofIdealObj_idealOfVars_pow_ite hd i j]
    split_ifs with hj
    · rw [Nat.choose_eq_zero_of_lt (by omega : d + Fintype.card V - 1 < d + i), zero_mul]
    · rfl
  · have hne : polyBetti (ofIdealObj V k ((idealOfVars V k) ^ d)
        (isHomogeneous_idealOfVars_pow V k d))
        (Fintype.card V - 1) ((d : ℤ) + (Fintype.card V - 1 : ℕ)) ≠ 0 := by
      rw [polyBetti_ofIdealObj_idealOfVars_pow hd (Fintype.card V - 1)]
      have heq : d + Fintype.card V - 1 = d + (Fintype.card V - 1) := by omega
      rw [heq, Nat.choose_self, one_mul]
      exact Nat.ne_of_gt (Nat.choose_pos (by omega))
    exact le_polyPd_of_polyBetti_ne_zero hne

/-- **Projective dimension of `MvPolynomial V k ⧸ (idealOfVars V k) ^ d`**: over a field `k` and
`[Fintype V]`, for `1 ≤ d`,
`polyPd (MvPolynomial V k ⧸ (idealOfVars V k) ^ d) = Fintype.card V`. -/
theorem polyPd_quotientIdealObj_idealOfVars_pow [Fintype V] {d : ℕ} (hd : 1 ≤ d) :
    polyPd (quotientIdealObj V k ((idealOfVars V k) ^ d)
        (isHomogeneous_idealOfVars_pow V k d)) =
      ((Fintype.card V : ℕ) : WithBot ℕ) := by
  by_cases hne : Nonempty V
  · rw [← polyPd_ofIdealObj_add_one (isHomogeneous_idealOfVars_pow V k d)
      (idealOfVars_pow_ne_bot d) (idealOfVars_pow_ne_top hd),
      polyPd_ofIdealObj_idealOfVars_pow hd]
    obtain ⟨m, hm⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Fintype.card_pos (α := V)))
    rw [hm]
    rfl
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [Fintype.card_eq_zero]
    refine le_antisymm ((polyPd_le_iff _ 0).mpr fun i hi j ↦ ?_)
      (le_polyPd_of_polyBetti_ne_zero (i := 0) (j := 0) ?_)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
      rw [← polyBetti_ofIdealObj_eq_succ_quotient (isHomogeneous_idealOfVars_pow V k d)
          (idealOfVars_pow_ne_top hd)]
      exact polyBetti_ofIdealObj_idealOfVars_pow_of_isEmpty hd m j
    · rw [polyBetti_quotientIdealObj_idealOfVars_pow_zero hd 0]
      exact one_ne_zero

end PowersOfVarsBetti

/-! ### 5. Concrete `[Nontrivial]` witness over `ℚ` -/

section ConcreteWitness

/-- Concrete `[Nontrivial]` witness on `(idealOfVars (Fin 3) ℚ) ^ 2` over `ℚ`:
`β_{0, 2} = 6`, `β_{1, 3} = 8`, `β_{2, 4} = 3`, off-strand `β_{1, 2} = 0`, `polyReg = 2`,
`polyPd = 2`, quotient `polyReg = 1`, and quotient `polyPd = 3`. -/
theorem witness_idealOfVars_sq_fin3_rat :
    let hI := isHomogeneous_idealOfVars_pow (Fin 3) ℚ 2
    polyBetti (ofIdealObj (Fin 3) ℚ ((idealOfVars (Fin 3) ℚ) ^ 2) hI) 0 2 = 6 ∧
      polyBetti (ofIdealObj (Fin 3) ℚ ((idealOfVars (Fin 3) ℚ) ^ 2) hI) 1 3 = 8 ∧
      polyBetti (ofIdealObj (Fin 3) ℚ ((idealOfVars (Fin 3) ℚ) ^ 2) hI) 2 4 = 3 ∧
      polyBetti (ofIdealObj (Fin 3) ℚ ((idealOfVars (Fin 3) ℚ) ^ 2) hI) 1 2 = 0 ∧
      polyReg (ofIdealObj (Fin 3) ℚ ((idealOfVars (Fin 3) ℚ) ^ 2) hI) = 2 ∧
      polyPd (ofIdealObj (Fin 3) ℚ ((idealOfVars (Fin 3) ℚ) ^ 2) hI) = 2 ∧
      polyReg (quotientIdealObj (Fin 3) ℚ ((idealOfVars (Fin 3) ℚ) ^ 2) hI) = 1 ∧
      polyPd (quotientIdealObj (Fin 3) ℚ ((idealOfVars (Fin 3) ℚ) ^ 2) hI) = 3 := by
  have hd : 1 ≤ 2 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (polyBetti_ofIdealObj_idealOfVars_pow (V := Fin 3) (k := ℚ) hd 0).trans (by decide)
  · exact (polyBetti_ofIdealObj_idealOfVars_pow (V := Fin 3) (k := ℚ) hd 1).trans (by decide)
  · exact (polyBetti_ofIdealObj_idealOfVars_pow (V := Fin 3) (k := ℚ) hd 2).trans (by decide)
  · exact polyBetti_ofIdealObj_idealOfVars_pow_eq_zero_of_ne hd (by decide)
  · exact polyReg_ofIdealObj_idealOfVars_pow hd
  · simpa using polyPd_ofIdealObj_idealOfVars_pow (V := Fin 3) (k := ℚ) hd
  · exact polyReg_quotientIdealObj_idealOfVars_pow hd
  · simpa using polyPd_quotientIdealObj_idealOfVars_pow (V := Fin 3) (k := ℚ) hd

end ConcreteWitness

end TauCeti
