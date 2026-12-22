module

public import PaperLib.Combinatorics.Words.WordPacking
public import PaperLib.Combinatorics.Words.NoncommPowerSeries
public import PaperLib.Combinatorics.NoncommSymmetricFunction.QuasisymmetricSeries

/-!
# Word Quasisymmetric Functions (`WQSym`) and the Malvenuto–Reutenauer Algebra (`FQSym`)

This module constructs the subalgebras of word quasisymmetric functions `WQSym R` and free
quasisymmetric (Malvenuto–Reutenauer) functions `FQSym R` inside formal noncommutative power
series `TauCeti.WordSeries ℕ+ R` over any commutative semiring $R$, together with their canonical
bases, multiplication formulas, and abelianization onto `NSym.QSymSeries R` under standard Lean
axioms:

1. **Word quasisymmetric functions (`WQSym R`)**:
   Defines `IsWordQuasisymmetric`, the subalgebra `wqsymSubalgebra R`, monomial basis elements
   `wqsymMonomial R u` indexed by `u : PackedWord`, the free basis `basisWQSymMonomial R`, the
   Malvenuto–Reutenauer/Novelli–Thibon product formula `wqsymMonomial_mul`, and the surjective
   abelianization `R`-algebra homomorphism `abelianizeWQSym R : WQSym R →ₐ[R] NSym.QSymSeries R`.
2. **Permutations and free quasisymmetric functions (`FQSym R`)**:
   Develops permutation words `PermWord`, the embedding `permToPackedWord`, standardization words
   `stdWord w`, the strict subalgebra `fqsymSubalgebra R` of `WQSym R`, the basis
   `basisFQSymG R` of fundamental-type elements `fqsymG R σ`, their expansion in `wqsymMonomial`,
   the shifted-shuffle product formula `fqsymG_mul`, and noncommutativity and strictness witnesses
   over `[Nontrivial R]`.

## References

- Jean-Christophe Novelli and Jean-Yves Thibon, *Polynomial realizations of some trialgebras*,
  Proc. FPSAC 2006, 243–254.
- Claudia Malvenuto and Christophe Reutenauer, *Duality between quasi-symmetric functions and the
  Solomon descent algebra*, J. Algebra 177 (1995), 967–982.
- Gérard Duchamp, Florent Hivert, and Jean-Yves Thibon, *Noncommutative symmetric functions VI:
  free quasi-symmetric functions and related algebras*, Internat. J. Algebra Comput. 12 (2002),
  671–717.
* Darij Grinberg, *Dual immaculate creation operators and a dendriform algebra structure on the
  quasisymmetric functions*, arXiv:1410.0079 (2014) (source licensed under CC0 1.0).
-/

public section

namespace WordQuasisymmetric

open Finset

/-! ### 1. Word Quasisymmetric Functions (`WQSym R`) -/

section WQSymSection

private lemma wordSeries_coeff_sum {ι α S : Type*} [AddCommMonoid S] (w : FreeMonoid ι)
    (s : Finset α) (f : α → TauCeti.WordSeries ι S) :
    TauCeti.WordSeries.coeff w (∑ i ∈ s, f i) =
      ∑ i ∈ s, TauCeti.WordSeries.coeff w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Predicate that a formal noncommutative power series `f : TauCeti.WordSeries ℕ+ R` is word
quasisymmetric: its coefficients depend only on `packWord w.toList`. -/
def IsWordQuasisymmetric (R : Type*) (f : TauCeti.WordSeries ℕ+ R) : Prop :=
  ∀ u v : FreeMonoid ℕ+, packWord u.toList = packWord v.toList →
    TauCeti.WordSeries.coeff u f = TauCeti.WordSeries.coeff v f

/-- Definitional unfolding of `IsWordQuasisymmetric`. -/
theorem isWordQuasisymmetric_def (R : Type*) (f : TauCeti.WordSeries ℕ+ R) :
    IsWordQuasisymmetric R f ↔
      ∀ u v : FreeMonoid ℕ+, packWord u.toList = packWord v.toList →
        TauCeti.WordSeries.coeff u f = TauCeti.WordSeries.coeff v f := Iff.rfl

/-- The `R`-subalgebra `wqsymSubalgebra R` of bounded-degree word quasisymmetric formal
noncommutative power series in `TauCeti.WordSeries ℕ+ R`. -/
noncomputable def wqsymSubalgebra (R : Type*) [CommSemiring R] :
    Subalgebra R (TauCeti.WordSeries ℕ+ R) where
  carrier := {f | f ∈ bddSubalgebra ℕ+ R ∧ IsWordQuasisymmetric R f}
  algebraMap_mem' r := ⟨(bddSubalgebra ℕ+ R).algebraMap_mem r, fun u v h ↦ by
    have hlen : u.toList.length = v.toList.length := by
      simpa [length_packWord] using congrArg List.length h
    have hnil : u.toList = [] ↔ v.toList = [] := by
      rw [← List.length_eq_zero_iff, hlen, List.length_eq_zero_iff]
    have hone : u = 1 ↔ v = 1 :=
      ⟨fun hu ↦ by
        have h1 : u.toList = [] := by rw [hu, FreeMonoid.toList_one]
        rw [← FreeMonoid.ofList_toList v, hnil.mp h1]; rfl,
      fun hv ↦ by
        have h1 : v.toList = [] := by rw [hv, FreeMonoid.toList_one]
        rw [← FreeMonoid.ofList_toList u, hnil.mpr h1]; rfl⟩
    classical
    simp only [TauCeti.WordSeries.coeff_algebraMap]
    exact if_congr hone rfl rfl⟩
  add_mem' hf hg := ⟨(bddSubalgebra ℕ+ R).add_mem hf.1 hg.1, fun u v h ↦ by
    rw [TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_add, hf.2 u v h, hg.2 u v h]⟩
  mul_mem' {f g} hf hg := ⟨(bddSubalgebra ℕ+ R).mul_mem hf.1 hg.1, fun u v h ↦ by
    have hlen : u.toList.length = v.toList.length := by
      simpa [length_packWord] using congrArg List.length h
    rw [TauCeti.WordSeries.coeff_mul_eq_sum_fin, TauCeti.WordSeries.coeff_mul_eq_sum_fin]
    refine Finset.sum_equiv (finCongr (congrArg (· + 1) hlen)) (fun _ ↦ by simp) fun i _ ↦ ?_
    exact congrArg₂ (· * ·)
      (hf.2 _ _ (by
        change packWord (u.toList.take i.val) = packWord (v.toList.take i.val)
        rw [← packWord_take, h, packWord_take]))
      (hg.2 _ _ (by
        change packWord (u.toList.drop i.val) = packWord (v.toList.drop i.val)
        rw [← packWord_drop, h, packWord_drop]))⟩

@[simp, grind =] theorem mem_wqsymSubalgebra_iff {R : Type*} [CommSemiring R]
    {f : TauCeti.WordSeries ℕ+ R} :
    f ∈ wqsymSubalgebra R ↔ f ∈ bddSubalgebra ℕ+ R ∧ IsWordQuasisymmetric R f := Iff.rfl

/-- The noncommutative `R`-algebra `WQSym R` of word quasisymmetric functions. -/
abbrev WQSym (R : Type*) [CommSemiring R] := ↥(wqsymSubalgebra R)

private lemma wqsym_ext {R : Type*} [CommSemiring R] {f g : WQSym R}
    (h : ∀ w : FreeMonoid ℕ+, TauCeti.WordSeries.coeff w f.val = TauCeti.WordSeries.coeff w g.val) :
    f = g := Subtype.ext (TauCeti.WordSeries.ext h)

/-- Monomial basis element $\mathbf{M}_u \in \mathrm{WQSym}(R)$ indexed by `u : PackedWord`,
summing formally over all words `w` with `packWord w.toList = u`. -/
noncomputable def wqsymMonomial (R : Type*) [CommSemiring R] (u : PackedWord) : WQSym R :=
  ⟨TauCeti.WordSeries.mk fun w ↦ if packWord w.toList = u.val then 1 else 0,
    mem_bddSubalgebra_iff.mpr ⟨u.val.length, fun w hw ↦ by
      rw [TauCeti.WordSeries.coeff_mk]
      exact ite_eq_right_iff.mpr fun h ↦ by
        have hlen := congrArg List.length h; rw [length_packWord] at hlen; omega⟩,
    fun x y hxy ↦ by simp only [TauCeti.WordSeries.coeff_mk]; rw [hxy]⟩

/-- Definitional unfolding of `wqsymMonomial`. -/
theorem wqsymMonomial_def (R : Type*) [CommSemiring R] (u : PackedWord) :
    (wqsymMonomial R u : TauCeti.WordSeries ℕ+ R) =
      TauCeti.WordSeries.mk fun w ↦ if packWord w.toList = u.val then 1 else 0 := by rfl

@[simp, grind =] theorem coeff_wqsymMonomial (R : Type*) [CommSemiring R] (u : PackedWord)
    (w : FreeMonoid ℕ+) :
    TauCeti.WordSeries.coeff w (wqsymMonomial R u : TauCeti.WordSeries ℕ+ R) =
      if packWord w.toList = u.val then 1 else 0 := by
  rw [wqsymMonomial_def, TauCeti.WordSeries.coeff_mk]

@[simp] theorem wqsymMonomial_nil (R : Type*) [CommSemiring R] :
    wqsymMonomial R ⟨[], isPackedWord_nil⟩ = 1 := by
  classical
  refine wqsym_ext fun w ↦ ?_
  rw [coeff_wqsymMonomial, Subalgebra.coe_one, TauCeti.WordSeries.coeff_one]
  refine if_congr ⟨fun h ↦ ?_, fun h ↦ by simp [h, FreeMonoid.toList_one]⟩ rfl rfl
  have hnil : w.toList = [] := List.length_eq_zero_iff.mp
    (by simpa [length_packWord] using congrArg List.length h)
  rw [← FreeMonoid.ofList_toList w, hnil]; rfl

/-- Finite set of all packed words of length `n`. -/
def packedWordsOfLength (n : ℕ) : Finset PackedWord :=
  ((Finset.univ : Finset (Fin n → Fin n)).image
    fun g ↦ List.ofFn fun i ↦ Nat.succPNat (g i).val).subtype IsPackedWord

/-- Definitional unfolding of `packedWordsOfLength`. -/
theorem packedWordsOfLength_def (n : ℕ) :
    packedWordsOfLength n = ((Finset.univ : Finset (Fin n → Fin n)).image
      fun g ↦ List.ofFn fun i ↦ Nat.succPNat (g i).val).subtype IsPackedWord := by rfl

@[simp, grind =] theorem mem_packedWordsOfLength_iff {n : ℕ} {u : PackedWord} :
    u ∈ packedWordsOfLength n ↔ u.val.length = n := by
  rw [packedWordsOfLength_def, Finset.mem_subtype, Finset.mem_image]
  refine ⟨fun ⟨g, _, hg⟩ ↦ by rw [← hg, List.length_ofFn], fun hlen ↦ ?_⟩
  have hlt (i : Fin n) : (u.val[i.val]'(hlen ▸ i.isLt)).val - 1 < n := by
    have hiu : i.val < u.val.length := hlen ▸ i.isLt
    have hle := le_card_wordSupport_of_isPackedWord u.property (List.getElem_mem hiu)
    have hcard : (wordSupport u.val).card ≤ u.val.length := by
      rw [wordSupport_def]; exact List.toFinset_card_le u.val
    have hpos := (u.val[i.val]'hiu).pos; omega
  refine ⟨fun i ↦ ⟨(u.val[i.val]'(hlen ▸ i.isLt)).val - 1, hlt i⟩, Finset.mem_univ _,
    List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ PNat.coe_inj.mp ?_⟩
  simp only [List.getElem_ofFn, Nat.succPNat_coe]; exact Nat.sub_add_cancel (u.val[k]'hk₂).pos

private lemma exists_length_bound_wqsym {R : Type*} [CommSemiring R] (f : WQSym R) :
    ∃ N : ℕ, ∀ w : FreeMonoid ℕ+, N < w.toList.length → TauCeti.WordSeries.coeff w f.val = 0 :=
  mem_bddSubalgebra_iff.mp f.property.1

private noncomputable def wqsymToFinsupp (R : Type*) [CommSemiring R] (f : WQSym R) :
    PackedWord →₀ R :=
  Finsupp.onFinset ((Finset.range ((exists_length_bound_wqsym f).choose + 1)).biUnion
      packedWordsOfLength)
    (fun u ↦ TauCeti.WordSeries.coeff (FreeMonoid.ofList u.val) f.val) fun u hu ↦
      Finset.mem_biUnion.mpr ⟨u.val.length, Finset.mem_range.mpr (by
        by_contra hge
        exact hu ((exists_length_bound_wqsym f).choose_spec (FreeMonoid.ofList u.val) (by
          rw [FreeMonoid.toList_ofList]; omega))),
        mem_packedWordsOfLength_iff.mpr rfl⟩

private lemma sum_ite_eq_one_zero {α R : Type*} [CommSemiring R] [DecidableEq α]
    (S : Finset α) (a : α) :
    (∑ x ∈ S, if a = x then (1 : R) else 0) = if a ∈ S then 1 else 0 := by
  by_cases ha : a ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h,
      Finset.sum_eq_single a (fun _ _ h ↦ ite_eq_right_iff.mpr fun e ↦ absurd e.symm h)
        (fun h ↦ absurd ha h)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    exact Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun e ↦ absurd (e ▸ hx) ha

private lemma sum_finsupp_single_eval {α R : Type*} [CommSemiring R] [DecidableEq α]
    (g : α →₀ R) (b : α) :
    (∑ x ∈ g.support, g x * (if b = x then (1 : R) else 0)) = g b := by
  by_cases hb : b ∈ g.support
  · rw [Finset.sum_eq_single b (fun x _ hne ↦ by simp [Ne.symm hne]) (fun h ↦ absurd hb h)]; simp
  · rw [Finsupp.notMem_support_iff.mp hb]
    exact Finset.sum_eq_zero fun x hx ↦ by simp [show b ≠ x from fun h ↦ hb (h ▸ hx)]

private lemma sum_cuts_indicator {R : Type*} [CommSemiring R] {ι : Type*}
    (len : ι → ℕ) (f : ι → List ℕ+ → Prop) [∀ a w, Decidable (f a w)] (a b : ι) (z : List ℕ+)
    (hlen : ∀ {c : ι} {w : List ℕ+}, f c w → w.length = len c) :
    (∑ i : Fin (z.length + 1),
        (if f a (z.take i.val) then (1 : R) else 0) * (if f b (z.drop i.val) then 1 else 0)) =
      if z.length = len a + len b ∧ f a (z.take (len a)) ∧ f b (z.drop (len a)) then 1
      else 0 := by
  by_cases hcond : z.length = len a + len b ∧ f a (z.take (len a)) ∧ f b (z.drop (len a))
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, Finset.sum_eq_single ⟨len a, by omega⟩]
    · simp [hcond.2.1, hcond.2.2]
    · intro i _ hne
      by_cases hta : f a (z.take i.val)
      · have h1 := hlen hta; rw [List.length_take] at h1
        have hi : i.val < z.length + 1 := i.isLt; have hz := hcond.1
        refine absurd (Fin.ext ?_) hne; change i.val = len a; omega
      · simp [hta]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hta : f a (z.take i.val)
    · by_cases hdb : f b (z.drop i.val)
      · have h1 := hlen hta; have h2 := hlen hdb
        rw [List.length_take] at h1; rw [List.length_drop] at h2
        have hi_lt := i.isLt; have hi : i.val = len a := by omega
        exact absurd ⟨by omega, hi ▸ hta, hi ▸ hdb⟩ hcond
      · simp [hdb]
    · simp [hta]

private noncomputable def wqsymEquivFinsupp (R : Type*) [CommSemiring R] :
    WQSym R ≃ₗ[R] (PackedWord →₀ R) where
  toFun := wqsymToFinsupp R
  invFun := Finsupp.linearCombination R (wqsymMonomial R)
  left_inv f := wqsym_ext fun w ↦ by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum,
      wordSeries_coeff_sum]
    simp_rw [Subalgebra.coe_smul, TauCeti.WordSeries.coeff_smul, coeff_wqsymMonomial, smul_eq_mul]
    let u : PackedWord := ⟨packWord w.toList, isPackedWord_packWord w.toList⟩
    have hsum : (∑ v ∈ (wqsymToFinsupp R f).support,
        wqsymToFinsupp R f v * (if packWord w.toList = v.val then (1 : R) else 0)) =
        wqsymToFinsupp R f u := by
      rw [← sum_finsupp_single_eval (wqsymToFinsupp R f) u]
      exact Finset.sum_congr rfl fun v _ ↦ congrArg (wqsymToFinsupp R f v * ·)
        (if_congr ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩ rfl rfl)
    rw [hsum]; simp only [wqsymToFinsupp, Finsupp.onFinset_apply]
    exact f.property.2 (FreeMonoid.ofList (packWord w.toList)) w
      (by simp [packWord_packWord])
  right_inv g := by
    ext u; simp only [wqsymToFinsupp, Finsupp.onFinset_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, AddSubmonoidClass.coe_finsetSum, wordSeries_coeff_sum, Subalgebra.coe_smul,
      TauCeti.WordSeries.coeff_smul, coeff_wqsymMonomial, smul_eq_mul,
      packWord_eq_self_of_isPackedWord u.property]
    rw [← sum_finsupp_single_eval g u]
    exact Finset.sum_congr rfl fun v _ ↦ congrArg (g v * ·)
      (if_congr ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩ rfl rfl)
  map_add' f₁ f₂ := by
    ext u; simp [wqsymToFinsupp, TauCeti.WordSeries.coeff_add]
  map_smul' c f := by
    ext u; simp [wqsymToFinsupp, TauCeti.WordSeries.coeff_smul]

/-- The monomial `R`-module basis `{\mathbf{M}_u}` of `WQSym R` indexed by `u : PackedWord`. -/
noncomputable def basisWQSymMonomial (R : Type*) [CommSemiring R] :
    Module.Basis PackedWord R (WQSym R) := Module.Basis.ofRepr (wqsymEquivFinsupp R)

@[simp] theorem basisWQSymMonomial_apply (R : Type*) [CommSemiring R] (u : PackedWord) :
    basisWQSymMonomial R u = wqsymMonomial R u := by
  rw [basisWQSymMonomial, Module.Basis.coe_ofRepr]
  exact (Finsupp.linearCombination_single R (1 : R) u).trans (one_smul R _)

@[simp] theorem basisWQSymMonomial_repr_apply (R : Type*) [CommSemiring R] (f : WQSym R)
    (u : PackedWord) :
    (basisWQSymMonomial R).repr f u =
      TauCeti.WordSeries.coeff (FreeMonoid.ofList u.val) f.val := by
  change wqsymToFinsupp R f u = _; simp [wqsymToFinsupp]

/-- Multiplication formula in the monomial basis of `WQSym R` (Malvenuto–Reutenauer /
Novelli–Thibon): $\mathbf{M}_u \mathbf{M}_v$ sums $\mathbf{M}_w$ over all packed words `w` of
length `u.val.length + v.val.length` whose prefix of length `u.val.length` packs to `u` and whose
suffix packs to `v`. -/
theorem wqsymMonomial_mul (R : Type*) [CommSemiring R] (u v : PackedWord) :
    wqsymMonomial R u * wqsymMonomial R v =
      ∑ w ∈ (packedWordsOfLength (u.val.length + v.val.length)).filter
        (fun w ↦ packWord (w.val.take u.val.length) = u.val ∧
          packWord (w.val.drop u.val.length) = v.val),
        wqsymMonomial R w := by
  refine wqsym_ext fun z ↦ ?_
  rw [Subalgebra.coe_mul, TauCeti.WordSeries.coeff_mul_eq_sum_fin,
    AddSubmonoidClass.coe_finsetSum, wordSeries_coeff_sum]
  simp_rw [coeff_wqsymMonomial]
  set S := (packedWordsOfLength (u.val.length + v.val.length)).filter
    fun w ↦ packWord (w.val.take u.val.length) = u.val ∧ packWord (w.val.drop u.val.length) = v.val
  let pz : PackedWord := ⟨packWord z.toList, isPackedWord_packWord z.toList⟩
  have hrhs : (∑ w ∈ S, if packWord z.toList = w.val then (1 : R) else 0) =
      if pz ∈ S then 1 else 0 :=
    (Finset.sum_congr rfl fun w _ ↦
      if_congr ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩ rfl rfl).trans
        (sum_ite_eq_one_zero S pz)
  have hpz_iff : pz ∈ S ↔
      z.toList.length = u.val.length + v.val.length ∧
        packWord (z.toList.take u.val.length) = u.val ∧
        packWord (z.toList.drop u.val.length) = v.val := by
    simp only [S, Finset.mem_filter, mem_packedWordsOfLength_iff, pz, length_packWord,
      packWord_take, packWord_drop]
  rw [hrhs, if_congr hpz_iff rfl rfl]
  exact sum_cuts_indicator (fun w : PackedWord ↦ w.val.length)
    (fun w x ↦ packWord x = w.val) u v z.toList fun h ↦ by
      simpa [length_packWord] using congrArg List.length h

/-- Over any nontrivial commutative semiring `R`, `WQSym R` is noncommutative, witnessed by
$\mathbf{M}_{[1]} \mathbf{M}_{[1, 2]} \ne \mathbf{M}_{[1, 2]} \mathbf{M}_{[1]}$. -/
theorem wqsymMonomial_noncomm (R : Type*) [CommSemiring R] [Nontrivial R] :
    wqsymMonomial R ⟨[1], isPackedWord_singleton_one⟩ *
        wqsymMonomial R ⟨[1, 2], isPackedWord_one_two⟩ ≠
      wqsymMonomial R ⟨[1, 2], isPackedWord_one_two⟩ *
        wqsymMonomial R ⟨[1], isPackedWord_singleton_one⟩ := by
  intro heq
  have hc := congrArg
    (fun x : WQSym R ↦ TauCeti.WordSeries.coeff (FreeMonoid.ofList [1, 1, 2]) x.val) heq
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, TauCeti.WordSeries.coeff_mul_ofList,
    TauCeti.WordSeries.coeff_mul_ofList] at hc
  change (∑ i : Fin 4, _) = ∑ i : Fin 4, _ at hc
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hc
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, List.take_zero, List.drop_zero,
    List.take_succ_cons, List.drop_succ_cons, coeff_wqsymMonomial] at hc
  have h1 : packWord [1] = [1] := packWord_singleton 1
  have h2 : packWord [1, 2] = [1, 2] := packWord_eq_self_of_isPackedWord isPackedWord_one_two
  have hn {w u : List ℕ+} (hl : w.length ≠ u.length) : packWord w ≠ u :=
    fun h ↦ hl (by simpa [length_packWord] using congrArg List.length h)
  have h31 : packWord [1, 1, 2] ≠ [1] := hn (by decide)
  have h32 : packWord [1, 1, 2] ≠ [1, 2] := hn (by decide)
  have h21 : packWord [1, 1] ≠ [1] := hn (by decide)
  have h22 : packWord [1, 1] ≠ [1, 2] := by
    rw [packWord_eq_self_of_isPackedWord isPackedWord_one_one]; decide
  simp [h1, h2, h31, h32, h21, h22] at hc

private lemma map_mem_wordsWithAbelianVector_of_orderIso {m₁ m₂ : ℕ+ →₀ ℕ}
    (e : ↥m₁.support ≃o ↥m₂.support) (he : ∀ x : ↥m₁.support, m₂ (e x) = m₁ x)
    (φ : ℕ+ → ℕ+) (hφ : ∀ {x : ℕ+} (hx : x ∈ m₁.support), φ x = (e ⟨x, hx⟩).val)
    {w : List ℕ+} (hw : w ∈ wordsWithAbelianVector m₁) :
    w.map φ ∈ wordsWithAbelianVector m₂ := by
  rw [mem_wordsWithAbelianVector] at hw ⊢
  ext y; rw [List.abelianVector_apply]
  by_cases hy : y ∈ m₂.support
  · obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    have hy_eq : y = φ x.val := by rw [hφ x.property, hx]
    have hcm := Multiset.count_map_eq_count φ (w : Multiset ℕ+) (by
      intro a ha b hb hab
      have ha' : a ∈ m₁.support :=
        hw ▸ List.support_abelianVector w ▸ List.mem_toFinset.mpr (Multiset.mem_coe.mp ha)
      have hb' : b ∈ m₁.support :=
        hw ▸ List.support_abelianVector w ▸ List.mem_toFinset.mpr (Multiset.mem_coe.mp hb)
      rw [hφ ha', hφ hb'] at hab; exact congrArg Subtype.val (e.injective (Subtype.ext hab))) x.val
      (by simpa [← hw, List.support_abelianVector] using x.property)
    have hcount : w.count x.val = m₂ y := by rw [← List.abelianVector_apply, hw, ← he x, hx]
    rw [← hy_eq] at hcm; simpa [Multiset.coe_count, hcount] using hcm
  · rw [Finsupp.notMem_support_iff.mp hy, List.count_eq_zero]
    rintro hmem; rcases List.mem_map.mp hmem with ⟨a, ha, rfl⟩
    have ha' : a ∈ m₁.support := hw ▸ List.support_abelianVector w ▸ List.mem_toFinset.mpr ha
    rw [hφ ha'] at hy; exact hy (e ⟨a, ha'⟩).property

private lemma abelianize_wqsym_mem (R : Type*) [CommSemiring R] (f : WQSym R) :
    abelianize R f.val ∈ NSym.qsymSeriesSubalgebra R := by
  refine NSym.mem_qsymSeriesSubalgebra_iff.mpr ⟨?_, NSym.isQuasisymmetricSeries_iff.mpr ?_⟩
  · obtain ⟨N, hN⟩ := mem_bddSubalgebra_iff.mp f.property.1
    exact NSym.mem_bddPowerSeriesSubalgebra_iff.mpr
      ⟨N, fun m hdeg ↦ coeff_abelianize_eq_zero_of_length_bound hN
        (by rw [Finsupp.sum, ← Finsupp.degree_apply]; exact hdeg)⟩
  · intro m₁ m₂ hm
    obtain ⟨e, he⟩ := (NSym.parikhComp_eq_iff_exists_orderIso m₁ m₂).mp hm
    let φ : ℕ+ → ℕ+ := fun x ↦ if hx : x ∈ m₁.support then (e ⟨x, hx⟩).val else 1
    let ψ : ℕ+ → ℕ+ := fun y ↦ if hy : y ∈ m₂.support then (e.symm ⟨y, hy⟩).val else 1
    have hφ {x : ℕ+} (hx : x ∈ m₁.support) : φ x = (e ⟨x, hx⟩).val := by
      dsimp only [φ]; split_ifs; rfl
    have hψ {y : ℕ+} (hy : y ∈ m₂.support) : ψ y = (e.symm ⟨y, hy⟩).val := by
      dsimp only [ψ]; split_ifs; rfl
    have he' : ∀ y : ↥m₂.support, m₁ (e.symm y) = m₂ y :=
      fun y ↦ by simpa using (he (e.symm y)).symm
    rw [coeff_abelianize, coeff_abelianize]
    refine Finset.sum_nbij' (fun w ↦ w.map φ) (fun w ↦ w.map ψ)
      (fun _ h ↦ map_mem_wordsWithAbelianVector_of_orderIso e he φ hφ h)
      (fun _ h ↦ map_mem_wordsWithAbelianVector_of_orderIso e.symm he' ψ hψ h) ?_ ?_ ?_
    · intro w hw; rw [mem_wordsWithAbelianVector] at hw
      rw [List.map_map]; refine (List.map_congr_left fun a ha ↦ ?_).trans (List.map_id w)
      have ha' : a ∈ m₁.support := hw ▸ List.support_abelianVector w ▸ List.mem_toFinset.mpr ha
      dsimp only [Function.comp_apply]; rw [hφ ha', hψ (e ⟨a, ha'⟩).property]; simp
    · intro w hw; rw [mem_wordsWithAbelianVector] at hw
      rw [List.map_map]; refine (List.map_congr_left fun a ha ↦ ?_).trans (List.map_id w)
      have ha' : a ∈ m₂.support := hw ▸ List.support_abelianVector w ▸ List.mem_toFinset.mpr ha
      dsimp only [Function.comp_apply]; rw [hψ ha', hφ (e.symm ⟨a, ha'⟩).property]; simp
    · intro w hw; rw [mem_wordsWithAbelianVector] at hw
      refine f.property.2 (FreeMonoid.ofList w) (FreeMonoid.ofList (w.map φ)) ?_
      change packWord w = packWord (w.map φ)
      refine (packWord_map_of_strictMonoOn fun a ha b hb hab ↦ ?_).symm
      have ha' : a ∈ m₁.support := hw ▸ List.support_abelianVector w ▸ List.mem_toFinset.mpr ha
      have hb' : b ∈ m₁.support := hw ▸ List.support_abelianVector w ▸ List.mem_toFinset.mpr hb
      rw [hφ ha', hφ hb']; exact e.strictMono hab

/-- Abelianization `R`-algebra homomorphism `WQSym R →ₐ[R] NSym.QSymSeries R`. -/
noncomputable def abelianizeWQSym (R : Type*) [CommSemiring R] :
    WQSym R →ₐ[R] NSym.QSymSeries R where
  toFun f := ⟨abelianize R f.val, abelianize_wqsym_mem R f⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)
  commutes' r := Subtype.ext ((abelianize R).commutes r)

@[simp, grind =] theorem coe_abelianizeWQSym (R : Type*) [CommSemiring R] (f : WQSym R) :
    (abelianizeWQSym R f : MvPowerSeries ℕ+ R) = abelianize R f.val := by rfl

/-- Underlying coefficient-evaluation form of `abelianizeWQSym`. -/
theorem abelianizeWQSym_apply (R : Type*) [CommSemiring R] (f : WQSym R) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff (R := R) m (abelianizeWQSym R f : MvPowerSeries ℕ+ R) =
      ∑ w ∈ wordsWithAbelianVector m, TauCeti.WordSeries.coeff (FreeMonoid.ofList w) f.val := by
  rw [coe_abelianizeWQSym, coeff_abelianize]

private lemma card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α)
    {l : ℕ} (hs : s.card = l) (k : Fin l) :
    (s.filter (· < s.orderEmbOfFin hs k)).card = k.val := by
  let g := s.orderEmbOfFin hs
  have hflt : s.filter (· < g k) = (Finset.univ.filter fun j : Fin l ↦ j < k).image g := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hx, hlt⟩ ↦ ?_, fun ⟨j, hj, hjx⟩ ↦ hjx ▸
      ⟨s.orderEmbOfFin_mem hs j, g.strictMono hj⟩⟩
    obtain ⟨j, rfl⟩ : x ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact ⟨j, g.lt_iff_lt.mp hlt, rfl⟩
  have hcard : (Finset.univ.filter fun j : Fin l ↦ j < k).image Fin.val = Finset.range k.val := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨j, hj, hjm⟩ ↦ hjm ▸ hj, fun hm ↦ ⟨⟨m, hm.trans k.isLt⟩, hm, rfl⟩⟩
  rw [hflt, Finset.card_image_of_injective _ g.injective,
    ← Finset.card_image_of_injective _ Fin.val_injective, hcard, Finset.card_range]

private lemma orderEmbOfFin_packed_apply {u : List ℕ+} (hu : IsPackedWord u)
    (k : Fin (wordSupport u).card) :
    (wordSupport u).orderEmbOfFin rfl k = Nat.succPNat k.val := by
  let f : Fin (wordSupport u).card ↪o ℕ+ :=
    ⟨⟨fun j ↦ Nat.succPNat j.val, fun _ _ h ↦ Fin.ext (Nat.succPNat_injective h)⟩,
      fun {a b} ↦ by
        change a.val.succPNat ≤ b.val.succPNat ↔ a ≤ b; rw [Nat.succPNat_le_succPNat]; rfl⟩
  have heq : (wordSupport u).orderEmbOfFin rfl = f :=
    (Finset.orderEmbOfFin_unique' rfl fun j ↦
      ((isPackedWord_card_iff u).mp hu _).mpr (by
        change (Nat.succPNat j.val).val ≤ _; rw [Nat.succPNat_coe]; exact j.isLt)).symm
  rw [heq]; rfl

/-- Abelianization sends each monomial basis element $\mathbf{M}_u$ ($u \in \mathrm{PackedWord}$)
to the quasisymmetric monomial $M_{\pi(u)}$ for $\pi(u) = \mathrm{parikhComp}(\mathrm{ab}(u))$. -/
theorem abelianize_wqsymMonomial (R : Type*) [CommSemiring R] (u : PackedWord) :
    abelianizeWQSym R (wqsymMonomial R u) =
      NSym.qsymMonomial R (NSym.parikhComp u.val.abelianVector) := by
  ext m; rw [abelianizeWQSym_apply, NSym.coeff_qsymMonomial]
  simp_rw [coeff_wqsymMonomial]
  by_cases hm : NSym.parikhComp m = NSym.parikhComp u.val.abelianVector
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    have hcard : m.support.card = (wordSupport u.val).card := by
      have hlen := congrArg List.length hm
      rwa [NSym.length_parikhComp, length_parikhComp_abelianVector] at hlen
    let g : Fin (wordSupport u.val).card ↪o ℕ+ := m.support.orderEmbOfFin hcard
    let φ : ℕ+ → ℕ+ := fun a ↦
      if ha : a.val - 1 < (wordSupport u.val).card then g ⟨a.val - 1, ha⟩ else 1
    have hlt_u {a : ℕ+} (ha : a ∈ u.val) : a.val - 1 < (wordSupport u.val).card := by
      have hle : a.val ≤ (wordSupport u.val).card :=
        le_card_wordSupport_of_isPackedWord u.property ha
      have hpos : 0 < a.val := a.pos; omega
    have hφ {a : ℕ+} (ha : a ∈ u.val) : φ a = g ⟨a.val - 1, hlt_u ha⟩ := by simp [φ, hlt_u ha]
    have hφ_succ (i : Fin (wordSupport u.val).card) : φ (Nat.succPNat i.val) = g i := by
      have hmem_u : Nat.succPNat i.val ∈ u.val := mem_wordSupport_iff.mp
        (((isPackedWord_card_iff u.val).mp u.property _).mpr
          (by rw [Nat.succPNat_coe]; exact i.isLt))
      rw [hφ hmem_u]; congr 1
    have hmono : ∀ a ∈ u.val, ∀ b ∈ u.val, a < b → φ a < φ b := fun a ha b hb hab ↦ by
      rw [hφ ha, hφ hb]; apply g.strictMono
      have hpos : 0 < a.val := a.pos; have hab' : a.val < b.val := hab
      change a.val - 1 < b.val - 1; omega
    have hinj : Set.InjOn φ {x | x ∈ (u.val : Multiset ℕ+)} := fun a ha b hb heq ↦ by
      rw [Set.mem_ofPred_eq, Multiset.mem_coe] at ha hb
      rcases lt_trichotomy a b with h | rfl | h
      · exact absurd heq (hmono a ha b hb h).ne
      · rfl
      · exact absurd heq.symm (hmono b hb a ha h).ne
    have hcount_eq (i : Fin (wordSupport u.val).card) :
        m (g i) = u.val.count (Nat.succPNat i.val) := by
      have hq := congrArg (fun l : List ℕ ↦ l[i.val]?) (congrArg (List.map PNat.val) hm)
      have hl : ((NSym.parikhComp m).map PNat.val)[i.val]? = some (m (g i)) := by
        rw [NSym.parikhComp_def, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [Finset.length_sort, hcard]; exact i.isLt)]
        simp [g, Finset.orderEmbOfFin_apply]
      have hr : ((NSym.parikhComp u.val.abelianVector).map PNat.val)[i.val]? =
          some (u.val.count (Nat.succPNat i.val)) := by
        rw [parikhComp_abelianVector, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [Finset.length_sort]; exact i.isLt)]
        have heq : ((wordSupport u.val).sort (· ≤ ·))[i.val]'(by
            rw [Finset.length_sort]; exact i.isLt) = Nat.succPNat i.val := by
          have ho := orderEmbOfFin_packed_apply u.property i; rwa [Finset.orderEmbOfFin_apply] at ho
        simp [heq]
      rw [hl, hr, Option.some.injEq] at hq; exact hq
    let w₀ : List ℕ+ := u.val.map φ
    have hw₀_ab : w₀.abelianVector = m := by
      ext y; rw [List.abelianVector_apply]
      by_cases hy : y ∈ m.support
      · obtain ⟨i, hi⟩ : y ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact hy
        have hmem_u : Nat.succPNat i.val ∈ u.val := mem_wordSupport_iff.mp
          (((isPackedWord_card_iff u.val).mp u.property _).mpr
            (by rw [Nat.succPNat_coe]; exact i.isLt))
        have hcm := Multiset.count_map_eq_count φ (u.val : Multiset ℕ+) hinj (Nat.succPNat i.val)
          (by simpa using hmem_u)
        have hcount : w₀.count y = u.val.count (Nat.succPNat i.val) := by
          rw [← hi, ← hφ_succ i]; simpa [w₀, Multiset.coe_count] using hcm
        rw [hcount, ← hi, hcount_eq i]
      · rw [Finsupp.notMem_support_iff.mp hy, List.count_eq_zero]
        rintro hmem; rcases List.mem_map.mp hmem with ⟨a, ha, rfl⟩
        rw [hφ ha] at hy; exact hy (m.support.orderEmbOfFin_mem hcard _)
    have hw₀_pack : packWord w₀ = u.val :=
      (packWord_map_of_strictMonoOn hmono).trans (packWord_eq_self_of_isPackedWord u.property)
    have huniq : ∀ w ∈ wordsWithAbelianVector m, packWord w = u.val → w = w₀ := by
      intro w hw hpw; rw [mem_wordsWithAbelianVector] at hw
      have hlen : w.length = u.val.length := by
        simpa [length_packWord] using congrArg List.length hpw
      refine List.ext_getElem (by simpa [w₀] using hlen) fun k hk₁ hk₂ ↦ ?_
      have hku : k < u.val.length := by simpa [w₀] using hk₂
      have hkw : k < w.length := hlen ▸ hku
      have hmem_m : w[k] ∈ m.support :=
        hw ▸ List.support_abelianVector w ▸ List.mem_toFinset.mpr (List.getElem_mem hkw)
      obtain ⟨i, hi⟩ : w[k] ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact hmem_m
      have hsm : w.toFinset = m.support := hw ▸ (List.support_abelianVector w).symm
      have hpr : Nat.succPNat (w.toFinset.filter (· < w[k])).card = Nat.succPNat i.val := by
        rw [hsm, ← hi, card_filter_lt_orderEmbOfFin m.support hcard i]
      have hget_u : u.val[k] = Nat.succPNat i.val := by
        have hq := congrArg (fun l : List ℕ+ ↦ l[k]?) hpw
        rw [packWord_def, List.getElem?_map,
          List.getElem?_eq_getElem hkw, List.getElem?_eq_getElem hku,
          Option.map_some, Option.some.injEq] at hq
        exact hq.symm.trans hpr
      have hw₀_k : w₀[k]'hk₂ = φ (u.val[k]'hku) := List.getElem_map φ
      rw [hw₀_k, hget_u, hφ_succ i, hi]
    rw [Finset.sum_eq_single w₀
      (fun w hw hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (huniq w hw h) hne)
      (fun hnot ↦ absurd (mem_wordsWithAbelianVector.mpr hw₀_ab) hnot)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hw₀_pack h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    refine Finset.sum_eq_zero fun w hw ↦ ite_eq_right_iff.mpr fun hpw ↦ ?_
    rw [mem_wordsWithAbelianVector] at hw
    exact absurd (by rw [← hw, ← parikhComp_packWord_abelianVector w, hpw]) hm

private def compToPackedWord : List ℕ+ → List ℕ+
  | [] => []
  | a :: α => List.replicate a.val 1 ++ (compToPackedWord α).map (· + 1)

private lemma isPackedWord_compToPackedWord (α : List ℕ+) : IsPackedWord (compToPackedWord α) := by
  rw [isPackedWord_def]
  refine ⟨α.length, fun i ↦ ?_⟩
  induction α generalizing i with
  | nil => simp [compToPackedWord, PNat.ne_zero]
  | cons a α ih =>
    simp only [compToPackedWord, wordSupport_append, Finset.mem_union, mem_wordSupport_iff,
      List.mem_replicate, List.mem_map, List.length_cons]
    refine ⟨?_, fun hi ↦ ?_⟩
    · rintro (⟨_, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Nat.le_add_left 1 α.length
      · have hbi : b.val ≤ α.length := (ih b).mp (mem_wordSupport_iff.mpr hb)
        rw [PNat.add_coe]; change b.val + 1 ≤ α.length + 1; omega
    · by_cases hi1 : i = 1
      · exact Or.inl ⟨a.ne_zero, hi1⟩
      · have hpos : 0 < i.val - 1 := by
          have := i.pos; exact Nat.sub_pos_of_lt (lt_of_le_of_ne this fun h ↦
            hi1 (PNat.coe_inj.mp h.symm))
        let b : ℕ+ := ⟨i.val - 1, hpos⟩
        have hb := mem_wordSupport_iff.mp ((ih b).mpr (by change i.val - 1 ≤ α.length; omega))
        exact Or.inr ⟨b, hb, PNat.coe_inj.mp (by change i.val - 1 + 1 = i.val; omega)⟩

private lemma count_compToPackedWord (α : List ℕ+) (x : ℕ+) :
    (compToPackedWord α).count x =
      (∑ k : Fin α.length, Finsupp.single (Nat.succPNat k.val) α[k.val].val) x := by
  induction α generalizing x with
  | nil => simp [compToPackedWord]
  | cons a α ih =>
    have hsum : (∑ k : Fin (a :: α).length,
        Finsupp.single (Nat.succPNat k.val) (a :: α)[k.val].val) x =
        Finsupp.single 1 a.val x +
          ∑ i : Fin α.length, Finsupp.single (Nat.succPNat (i.val + 1)) α[i.val].val x := by
      rw [sum_apply]
      exact Fin.sum_univ_succ fun k : Fin (α.length + 1) ↦
        Finsupp.single (Nat.succPNat k.val) (a :: α)[k.val].val x
    rw [compToPackedWord, List.count_append, List.count_replicate, hsum]
    by_cases hx1 : x = 1
    · subst hx1
      have hc0 : ((compToPackedWord α).map (· + 1)).count 1 = 0 := by
        rw [List.count_eq_zero, List.mem_map]; rintro ⟨b, _, hb1⟩
        have hb1' : b.val + 1 = 1 := by
          simpa [PNat.add_coe, PNat.one_coe] using congrArg PNat.val hb1
        have hbz : 0 < b.val := b.pos; omega
      have hs0 : ∑ i : Fin α.length, Finsupp.single (Nat.succPNat (i.val + 1)) α[i.val].val 1 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (fun h ↦
          Nat.succ_ne_zero _ (Nat.succPNat_injective h.symm))
      simp [hc0, hs0]
    · have hpos : 0 < x.val - 1 := by
        have := x.pos; exact Nat.sub_pos_of_lt (lt_of_le_of_ne this fun h ↦
          hx1 (PNat.coe_inj.mp h.symm))
      let y : ℕ+ := ⟨x.val - 1, hpos⟩
      have hinj : Function.Injective (fun b : ℕ+ ↦ b + 1) := fun b₁ b₂ h ↦
        PNat.eq (Nat.succ_inj.mp (congrArg PNat.val h))
      have hxy : y + 1 = x :=
        PNat.coe_inj.mp (by change x.val - 1 + 1 = x.val; exact Nat.sub_add_cancel x.pos)
      have hcm : ((compToPackedWord α).map (· + 1)).count x = (compToPackedWord α).count y := by
        simpa [hxy] using List.count_map_of_injective (compToPackedWord α) (· + 1) hinj y
      have hbeq : (1 == x) = false := beq_false_of_ne (Ne.symm hx1)
      rw [hbeq, ite_eq_right_iff.mpr (by simp), zero_add, hcm, ih y, sum_apply,
        Finsupp.single_eq_of_ne hx1, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.single_apply, Finsupp.single_apply]
      have hiff : y = Nat.succPNat i.val ↔ x = Nat.succPNat (i.val + 1) := by
        rw [← PNat.coe_inj, ← PNat.coe_inj, Nat.succPNat_coe, Nat.succPNat_coe]
        have hxpos : 0 < x.val := x.pos
        change x.val - 1 = i.val + 1 ↔ x.val = i.val + 1 + 1; omega
      exact if_congr hiff rfl rfl

private lemma parikhComp_compToPackedWord (α : List ℕ+) :
    NSym.parikhComp (compToPackedWord α).abelianVector = α := by
  let f : Fin α.length ↪o ℕ+ :=
    ⟨⟨fun k ↦ Nat.succPNat k.val, fun _ _ h ↦ Fin.ext (Nat.succPNat_injective h)⟩,
      fun {a b} ↦ by
        change a.val.succPNat ≤ b.val.succPNat ↔ a ≤ b; rw [Nat.succPNat_le_succPNat]; rfl⟩
  refine (NSym.parikhComp_eq_iff (compToPackedWord α).abelianVector α).mpr ⟨f, ?_⟩
  ext x; rw [List.abelianVector_apply]; exact count_compToPackedWord α x

/-- `abelianizeWQSym R` is surjective onto `NSym.QSymSeries R`. -/
theorem abelianizeWQSym_surjective (R : Type*) [CommSemiring R] :
    Function.Surjective (abelianizeWQSym R) := by
  intro F; classical
  have hexp : F = ∑ α ∈ ((NSym.basisQSymMonomial R).repr F).support,
      ((NSym.basisQSymMonomial R).repr F α) • NSym.qsymMonomial R α := by
    have h := (NSym.basisQSymMonomial R).linearCombination_repr F
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    simpa [NSym.basisQSymMonomial_apply] using h.symm
  refine ⟨∑ α ∈ ((NSym.basisQSymMonomial R).repr F).support,
      ((NSym.basisQSymMonomial R).repr F α) •
        wqsymMonomial R ⟨compToPackedWord α, isPackedWord_compToPackedWord α⟩, ?_⟩
  rw [map_sum]; conv_rhs => rw [hexp]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [AlgHom.map_smul_of_tower, abelianize_wqsymMonomial, parikhComp_compToPackedWord]

end WQSymSection

/-! ### 2. Permutations, Standardization Words, and Malvenuto–Reutenauer `FQSym R` -/

section FQSymSection

/-- Subtype of permutation words: packed duplicate-free words in `List ℕ+`. -/
abbrev PermWord := {w : List ℕ+ // IsPackedWord w ∧ w.Nodup}

/-- Canonical embedding sending a finite permutation `(n, σ)` to its packed word
`[σ(0) + 1, …, σ(n - 1) + 1]`. -/
def permToPackedWord (σ : Σ n : ℕ, Equiv.Perm (Fin n)) : PackedWord :=
  ⟨List.ofFn fun i : Fin σ.1 ↦ Nat.succPNat (σ.2 i).val,
    (isPackedWord_def _).mpr ⟨σ.1, fun a ↦ by
      rw [mem_wordSupport_iff, List.mem_ofFn]
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (by rw [Nat.succPNat_coe]; exact (σ.2 i).isLt), fun ha ↦ ?_⟩
      refine ⟨σ.2.symm ⟨a.val - 1, by have := a.pos; omega⟩, PNat.coe_inj.mp ?_⟩
      rw [Equiv.apply_symm_apply, Nat.succPNat_coe]; exact Nat.sub_add_cancel a.pos⟩⟩

/-- Definitional unfolding of `permToPackedWord`. -/
theorem permToPackedWord_def (σ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    (permToPackedWord σ).val = List.ofFn fun i : Fin σ.1 ↦ Nat.succPNat (σ.2 i).val := by rfl

@[simp, grind =] theorem length_permToPackedWord (σ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    (permToPackedWord σ).val.length = σ.1 := by rw [permToPackedWord_def, List.length_ofFn]

private lemma getElem_permToPackedWord (σ : Σ n : ℕ, Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k < (permToPackedWord σ).val.length) :
    (permToPackedWord σ).val[k] = Nat.succPNat (σ.2 ⟨k, length_permToPackedWord σ ▸ hk⟩).val := by
  simp [permToPackedWord_def]

@[simp] theorem nodup_permToPackedWord (σ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    (permToPackedWord σ).val.Nodup := by
  rw [permToPackedWord_def, List.nodup_ofFn]
  intro i j hij; exact σ.2.injective (Fin.ext (Nat.succPNat_injective hij))

/-- `permToPackedWord` is injective. -/
theorem permToPackedWord_injective : Function.Injective permToPackedWord := by
  rintro ⟨n₁, σ₁⟩ ⟨n₂, σ₂⟩ heq
  have hval := congrArg Subtype.val heq
  have hlen : n₁ = n₂ := by simpa [length_permToPackedWord] using congrArg List.length hval
  subst hlen; refine Sigma.ext rfl (heq_of_eq (Equiv.ext fun i ↦ Fin.ext ?_))
  have hget := congrArg (fun l : List ℕ+ ↦ l[i.val]?) hval
  rw [permToPackedWord_def, permToPackedWord_def, List.getElem?_ofFn, List.getElem?_ofFn] at hget
  simp only [i.isLt, ↓reduceDIte, Option.some.injEq] at hget; exact Nat.succPNat_injective hget

/-- A packed word lies in the range of `permToPackedWord` iff it has no duplicate letters. -/
theorem mem_range_permToPackedWord_iff {w : PackedWord} :
    w ∈ Set.range permToPackedWord ↔ w.val.Nodup := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ nodup_permToPackedWord σ, fun hnd ↦ ?_⟩
  let n := w.val.length
  have hcard : (wordSupport w.val).card = n := by
    rw [wordSupport_def]; exact List.toFinset_card_of_nodup hnd
  have hlt (i : Fin n) : (w.val[i.val]'i.isLt).val - 1 < n := by
    have hle := le_card_wordSupport_of_isPackedWord w.property (List.getElem_mem i.isLt)
    have hpos := (w.val[i.val]'i.isLt).pos; omega
  let f : Fin n → Fin n := fun i ↦ ⟨(w.val[i.val]'i.isLt).val - 1, hlt i⟩
  have hinj : Function.Injective f := fun i j hij ↦ by
    have hget : w.val.get i = w.val.get j := PNat.coe_inj.mp (by
      have hi := (w.val[i.val]'i.isLt).pos; have hj := (w.val[j.val]'j.isLt).pos
      have hv := congrArg Fin.val hij
      change (w.val[i.val]'i.isLt).val - 1 = (w.val[j.val]'j.isLt).val - 1 at hv
      rw [List.get_eq_getElem, List.get_eq_getElem]; omega)
    exact (List.nodup_iff_injective_get.mp hnd) hget
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨⟨n, σ⟩, Subtype.ext (List.ext_getElem (by simp [n]) fun k hk₁ hk₂ ↦ PNat.coe_inj.mp ?_)⟩
  rw [getElem_permToPackedWord]; simp only [Nat.succPNat_coe, Equiv.ofBijective_apply, σ, f]
  exact Nat.sub_add_cancel (w.val[k]'hk₂).pos

/-- Standardization word `stdWord w` in `List ℕ+` corresponding to `w.stdPerm`. -/
def stdWord (w : List ℕ+) : List ℕ+ :=
  List.ofFn fun i : Fin w.length ↦ Nat.succPNat (w.stdPerm i).val

/-- Definitional unfolding of `stdWord`. -/
theorem stdWord_def (w : List ℕ+) :
    stdWord w = List.ofFn fun i : Fin w.length ↦ Nat.succPNat (w.stdPerm i).val := by rfl

/-- Sigma-packaged Schensted standard permutation `(w.length, w.stdPerm)`. -/
def stdPermSigma (w : List ℕ+) : Σ n : ℕ, Equiv.Perm (Fin n) := ⟨w.length, w.stdPerm⟩

/-- Definitional unfolding of `stdPermSigma`. -/
theorem stdPermSigma_def (w : List ℕ+) : stdPermSigma w = ⟨w.length, w.stdPerm⟩ := by rfl

/-- `stdWord w` equals `(permToPackedWord (stdPermSigma w)).val`. -/
theorem stdWord_eq_permToPackedWord (w : List ℕ+) :
    stdWord w = (permToPackedWord (stdPermSigma w)).val := by rfl

@[simp, grind =] theorem length_stdWord (w : List ℕ+) : (stdWord w).length = w.length := by
  rw [stdWord_def, List.length_ofFn]

private lemma getElem_stdWord (w : List ℕ+) (k : ℕ) (hk : k < (stdWord w).length) :
    (stdWord w)[k] = Nat.succPNat (w.stdPerm ⟨k, length_stdWord w ▸ hk⟩).val := by
  simp [stdWord_def]

@[simp, grind =] theorem stdWord_nil : stdWord [] = [] := by rfl

@[simp, grind =] theorem stdWord_singleton (a : ℕ+) : stdWord [a] = [1] := by
  have hv : (([a] : List ℕ+).stdPerm 0).val = 0 :=
    Nat.lt_one_iff.mp (([a] : List ℕ+).stdPerm 0).isLt
  rw [stdWord_def, List.ofFn_succ, List.ofFn_zero, hv]; rfl

@[simp] theorem isPackedWord_stdWord (w : List ℕ+) : IsPackedWord (stdWord w) := by
  rw [stdWord_eq_permToPackedWord]; exact (permToPackedWord (stdPermSigma w)).property

@[simp] theorem nodup_stdWord (w : List ℕ+) : (stdWord w).Nodup := by
  rw [stdWord_eq_permToPackedWord]; exact nodup_permToPackedWord (stdPermSigma w)

/-- Two words have the same `stdWord` iff they have the same `stdPermSigma`. -/
theorem stdWord_eq_iff_stdPermSigma_eq {u v : List ℕ+} :
    stdWord u = stdWord v ↔ stdPermSigma u = stdPermSigma v := by
  rw [stdWord_eq_permToPackedWord, stdWord_eq_permToPackedWord, Subtype.val_inj,
    permToPackedWord_injective.eq_iff]

private lemma sigma_permCongr_eq {m n : ℕ} (h : m = n) (π : Equiv.Perm (Fin n)) :
    (⟨m, (finCongr h.symm).permCongr π⟩ : Σ k : ℕ, Equiv.Perm (Fin k)) = ⟨n, π⟩ := by
  subst h; exact Sigma.ext rfl (heq_of_eq (Equiv.ext fun _ ↦ rfl))

/-- Standardizing the word representation of a permutation recovers the permutation. -/
@[simp] theorem stdPermSigma_permToPackedWord (σ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    stdPermSigma (permToPackedWord σ).val = σ := by
  rcases σ with ⟨n, π⟩
  have hlen : (permToPackedWord ⟨n, π⟩).val.length = n := length_permToPackedWord ⟨n, π⟩
  have hperm : (permToPackedWord ⟨n, π⟩).val.stdPerm = (finCongr hlen.symm).permCongr π := by
    symm; rw [List.eq_stdPerm_iff]; intro i j
    simp only [Equiv.permCongr_apply, finCongr_apply, List.get_eq_getElem,
      getElem_permToPackedWord, Nat.succPNat_lt_succPNat]
    refine ⟨Or.inl, fun h ↦ h.elim id fun ⟨heq, hij⟩ ↦ ?_⟩
    have hij' : i.cast hlen = j.cast hlen := π.injective (Fin.ext (Nat.succPNat_injective heq))
    have hij_val : i.val = j.val := by simpa using congrArg Fin.val hij'
    exact absurd (Fin.ext hij_val) hij.ne
  rw [stdPermSigma_def, hperm]; exact sigma_permCongr_eq hlen π

/-- `stdWord` fixes every permutation word `(permToPackedWord σ).val`. -/
@[simp] theorem stdWord_permToPackedWord (σ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    stdWord (permToPackedWord σ).val = (permToPackedWord σ).val := by
  rw [stdWord_eq_permToPackedWord, stdPermSigma_permToPackedWord]

/-- Packing preserves `stdWord`: `stdWord (packWord w) = stdWord w`. -/
@[simp, grind =] theorem stdWord_packWord (w : List ℕ+) : stdWord (packWord w) = stdWord w := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ PNat.coe_inj.mp ?_
  rw [getElem_stdWord (packWord w) k hk₁, getElem_stdWord w k hk₂, Nat.succPNat_coe,
    Nat.succPNat_coe]
  exact congrArg (· + 1) (stdPerm_packWord_apply w ⟨k, length_stdWord (packWord w) ▸ hk₁⟩)

/-- Packing preserves `stdPermSigma`: `stdPermSigma (packWord w) = stdPermSigma w`. -/
theorem stdPermSigma_packWord (w : List ℕ+) : stdPermSigma (packWord w) = stdPermSigma w :=
  stdWord_eq_iff_stdPermSigma_eq.mp (stdWord_packWord w)

private lemma stdWord_get_lt_iff (w : List ℕ+) (i j : Fin (stdWord w).length) :
    (stdWord w).get i < (stdWord w).get j ↔
      w.stdPerm (i.cast (length_stdWord w)) < w.stdPerm (j.cast (length_stdWord w)) := by
  rw [List.get_eq_getElem, List.get_eq_getElem, getElem_stdWord, getElem_stdWord,
    Nat.succPNat_lt_succPNat]; rfl

private lemma stdWord_eq_of_lt_equiv {u v : List ℕ+} (hnd : u.Nodup) (hlen : u.length = v.length)
    (h : ∀ i j : Fin u.length, u.get i < u.get j ↔
      v.get (i.cast hlen) < v.get (j.cast hlen) ∨
        (v.get (i.cast hlen) = v.get (j.cast hlen) ∧ i.cast hlen < j.cast hlen)) :
    stdWord u = stdWord v := by
  have hperm : u.stdPerm = (finCongr hlen.symm).permCongr v.stdPerm := by
    symm; rw [List.eq_stdPerm_iff]; intro i j
    simp only [Equiv.permCongr_apply, finCongr_apply]
    change v.stdPerm (i.cast hlen) < v.stdPerm (j.cast hlen) ↔ _
    rw [List.stdPerm_lt_iff, ← h i j]
    exact ⟨Or.inl, fun hx ↦ hx.elim id fun ⟨heq, hij⟩ ↦
      absurd ((List.nodup_iff_injective_get.mp hnd) heq) hij.ne⟩
  refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ PNat.coe_inj.mp ?_
  rw [getElem_stdWord u k hk₁, getElem_stdWord v k hk₂, Nat.succPNat_coe, Nat.succPNat_coe, hperm]
  rfl

/-- `stdWord` is idempotent: `stdWord (stdWord w) = stdWord w`. -/
@[simp, grind =] theorem stdWord_stdWord (w : List ℕ+) : stdWord (stdWord w) = stdWord w := by
  rw [stdWord_eq_permToPackedWord w, stdWord_permToPackedWord]

/-- `stdWord` of a prefix of `stdWord w` equals `stdWord` of the corresponding prefix of `w`. -/
@[simp, grind =] theorem stdWord_take (w : List ℕ+) (ℓ : ℕ) :
    stdWord ((stdWord w).take ℓ) = stdWord (w.take ℓ) := by
  refine stdWord_eq_of_lt_equiv ((nodup_stdWord w).sublist (List.take_sublist _ _)) (by simp)
    fun i j ↦ ?_
  have hi : i.val < w.length :=
    lt_of_lt_of_le (by simpa [length_stdWord] using i.isLt) (Nat.min_le_right _ _)
  have hj : j.val < w.length :=
    lt_of_lt_of_le (by simpa [length_stdWord] using j.isLt) (Nat.min_le_right _ _)
  have hgi : ((stdWord w).take ℓ).get i = (stdWord w).get ⟨i.val, length_stdWord w ▸ hi⟩ := by
    simp [List.get_eq_getElem]
  have hgj : ((stdWord w).take ℓ).get j = (stdWord w).get ⟨j.val, length_stdWord w ▸ hj⟩ := by
    simp [List.get_eq_getElem]
  rw [hgi, hgj, stdWord_get_lt_iff]; change w.stdPerm ⟨i.val, hi⟩ < w.stdPerm ⟨j.val, hj⟩ ↔ _
  rw [List.stdPerm_lt_iff]; simp only [List.get_eq_getElem, List.getElem_take]; rfl

/-- `stdWord` of a suffix of `stdWord w` equals `stdWord` of the corresponding suffix of `w`. -/
@[simp, grind =] theorem stdWord_drop (w : List ℕ+) (ℓ : ℕ) :
    stdWord ((stdWord w).drop ℓ) = stdWord (w.drop ℓ) := by
  refine stdWord_eq_of_lt_equiv ((nodup_stdWord w).sublist (List.drop_sublist _ _)) (by simp)
    fun i j ↦ ?_
  have hi : ℓ + i.val < w.length := by
    have hi' : (i : ℕ) < (stdWord w).length - ℓ := lt_of_lt_of_eq i.isLt List.length_drop
    rw [length_stdWord] at hi'; omega
  have hj : ℓ + j.val < w.length := by
    have hj' : (j : ℕ) < (stdWord w).length - ℓ := lt_of_lt_of_eq j.isLt List.length_drop
    rw [length_stdWord] at hj'; omega
  have hgi : ((stdWord w).drop ℓ).get i = (stdWord w).get ⟨ℓ + i.val, length_stdWord w ▸ hi⟩ := by
    simp [List.get_eq_getElem]
  have hgj : ((stdWord w).drop ℓ).get j = (stdWord w).get ⟨ℓ + j.val, length_stdWord w ▸ hj⟩ := by
    simp [List.get_eq_getElem]
  rw [hgi, hgj, stdWord_get_lt_iff]
  change w.stdPerm ⟨ℓ + i.val, hi⟩ < w.stdPerm ⟨ℓ + j.val, hj⟩ ↔ _
  rw [List.stdPerm_lt_iff]; simp only [List.get_eq_getElem, List.getElem_drop]
  change _ ↔ _ ∨ _ ∧ i.val < j.val; simp only [Fin.mk_lt_mk, Nat.add_lt_add_iff_left]; rfl

private lemma stdPermSigma_take_stdWord (w : List ℕ+) (ℓ : ℕ) :
    stdPermSigma ((stdWord w).take ℓ) = stdPermSigma (w.take ℓ) :=
  stdWord_eq_iff_stdPermSigma_eq.mp (stdWord_take w ℓ)

private lemma stdPermSigma_drop_stdWord (w : List ℕ+) (ℓ : ℕ) :
    stdPermSigma ((stdWord w).drop ℓ) = stdPermSigma (w.drop ℓ) :=
  stdWord_eq_iff_stdPermSigma_eq.mp (stdWord_drop w ℓ)

/-- The Malvenuto–Reutenauer subalgebra `fqsymSubalgebra R` inside `WQSym R`, consisting of word
quasisymmetric series whose coefficients depend only on `stdWord w.toList`. -/
noncomputable def fqsymSubalgebra (R : Type*) [CommSemiring R] : Subalgebra R (WQSym R) where
  carrier := {f : WQSym R | ∀ u v : FreeMonoid ℕ+, stdWord u.toList = stdWord v.toList →
    TauCeti.WordSeries.coeff u f.val = TauCeti.WordSeries.coeff v f.val}
  algebraMap_mem' r u v huv := by
    have hlen : u.toList.length = v.toList.length := by
      simpa [length_stdWord] using congrArg List.length huv
    have hnil : u.toList = [] ↔ v.toList = [] := by
      rw [← List.length_eq_zero_iff, hlen, List.length_eq_zero_iff]
    have hone : u = 1 ↔ v = 1 :=
      ⟨fun hu ↦ by
        have h1 : u.toList = [] := by rw [hu, FreeMonoid.toList_one]
        rw [← FreeMonoid.ofList_toList v, hnil.mp h1]; rfl,
      fun hv ↦ by
        have h1 : v.toList = [] := by rw [hv, FreeMonoid.toList_one]
        rw [← FreeMonoid.ofList_toList u, hnil.mpr h1]; rfl⟩
    classical
    change TauCeti.WordSeries.coeff u (algebraMap R (TauCeti.WordSeries ℕ+ R) r) =
      TauCeti.WordSeries.coeff v (algebraMap R (TauCeti.WordSeries ℕ+ R) r)
    simp only [TauCeti.WordSeries.coeff_algebraMap]
    exact if_congr hone rfl rfl
  add_mem' {f g} hf hg u v huv := by
    change TauCeti.WordSeries.coeff u (f.val + g.val) = TauCeti.WordSeries.coeff v (f.val + g.val)
    rw [TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_add, hf u v huv, hg u v huv]
  mul_mem' {f g} hf hg u v huv := by
    have hlen : u.toList.length = v.toList.length := by
      simpa [length_stdWord] using congrArg List.length huv
    change TauCeti.WordSeries.coeff u (f.val * g.val) = TauCeti.WordSeries.coeff v (f.val * g.val)
    rw [TauCeti.WordSeries.coeff_mul_eq_sum_fin, TauCeti.WordSeries.coeff_mul_eq_sum_fin]
    refine Finset.sum_equiv (finCongr (congrArg (· + 1) hlen)) (fun _ ↦ by simp) fun i _ ↦ ?_
    exact congrArg₂ (· * ·)
      (hf _ _ (by
        change stdWord (u.toList.take i.val) = stdWord (v.toList.take i.val)
        rw [← stdWord_take, huv, stdWord_take]))
      (hg _ _ (by
        change stdWord (u.toList.drop i.val) = stdWord (v.toList.drop i.val)
        rw [← stdWord_drop, huv, stdWord_drop]))

@[simp, grind =] theorem mem_fqsymSubalgebra_iff {R : Type*} [CommSemiring R] {f : WQSym R} :
    f ∈ fqsymSubalgebra R ↔ ∀ u v : FreeMonoid ℕ+, stdWord u.toList = stdWord v.toList →
      TauCeti.WordSeries.coeff u f.val = TauCeti.WordSeries.coeff v f.val := Iff.rfl

/-- The Malvenuto–Reutenauer `R`-algebra `FQSym R` of free quasisymmetric functions. -/
abbrev FQSym (R : Type*) [CommSemiring R] := ↥(fqsymSubalgebra R)

private lemma fqsym_ext {R : Type*} [CommSemiring R] {f g : FQSym R}
    (h : ∀ w : FreeMonoid ℕ+,
      TauCeti.WordSeries.coeff w f.val.val = TauCeti.WordSeries.coeff w g.val.val) :
    f = g := Subtype.ext (wqsym_ext h)

/-- Fundamental-type basis element $\mathbf{G}_\sigma \in \mathrm{FQSym}(R)$ indexed by a finite
permutation $\sigma \in \mathfrak{S}_n$, summing over all words `w` with
`stdPermSigma w.toList = σ`. -/
noncomputable def fqsymG (R : Type*) [CommSemiring R] (σ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    FQSym R :=
  ⟨⟨TauCeti.WordSeries.mk fun w ↦ if stdWord w.toList = (permToPackedWord σ).val then 1 else 0,
    mem_bddSubalgebra_iff.mpr ⟨σ.1, fun w hw ↦ by
      rw [TauCeti.WordSeries.coeff_mk]
      exact ite_eq_right_iff.mpr fun h ↦ by
        have hlen := congrArg List.length h
        rw [length_stdWord, length_permToPackedWord] at hlen; omega⟩,
    fun x y hxy ↦ by
      simp only [TauCeti.WordSeries.coeff_mk]
      rw [← stdWord_packWord x.toList, hxy, stdWord_packWord y.toList]⟩,
    fun u v huv ↦ by simp only [TauCeti.WordSeries.coeff_mk]; rw [huv]⟩

/-- Definitional unfolding of `fqsymG`. -/
theorem fqsymG_def (R : Type*) [CommSemiring R] (σ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    ((fqsymG R σ : WQSym R) : TauCeti.WordSeries ℕ+ R) =
      TauCeti.WordSeries.mk fun w ↦
        if stdWord w.toList = (permToPackedWord σ).val then 1 else 0 := by rfl

@[simp, grind =] theorem coeff_fqsymG (R : Type*) [CommSemiring R]
    (σ : Σ n : ℕ, Equiv.Perm (Fin n)) (w : FreeMonoid ℕ+) :
    TauCeti.WordSeries.coeff w ((fqsymG R σ : WQSym R) : TauCeti.WordSeries ℕ+ R) =
      if stdWord w.toList = (permToPackedWord σ).val then 1 else 0 := by
  rw [fqsymG_def, TauCeti.WordSeries.coeff_mk]

/-- Coefficient of `fqsymG R σ` expressed directly via `stdPermSigma w.toList = σ`. -/
theorem coeff_fqsymG_stdPermSigma (R : Type*) [CommSemiring R]
    (σ : Σ n : ℕ, Equiv.Perm (Fin n)) (w : FreeMonoid ℕ+) :
    TauCeti.WordSeries.coeff w ((fqsymG R σ : WQSym R) : TauCeti.WordSeries ℕ+ R) =
      if stdPermSigma w.toList = σ then 1 else 0 := by
  classical
  rw [coeff_fqsymG, stdWord_eq_permToPackedWord]
  exact if_congr (Subtype.val_inj.trans permToPackedWord_injective.eq_iff) rfl rfl

@[simp] theorem fqsymG_nil (R : Type*) [CommSemiring R] : fqsymG R ⟨0, 1⟩ = 1 := by
  classical
  refine fqsym_ext fun w ↦ ?_
  rw [coeff_fqsymG, Subalgebra.coe_one, Subalgebra.coe_one, TauCeti.WordSeries.coeff_one]
  refine if_congr ⟨fun h ↦ ?_, fun h ↦ by
    subst h; simp [FreeMonoid.toList_one, permToPackedWord_def]⟩ rfl rfl
  have hnil : w.toList = [] := List.length_eq_zero_iff.mp
    (by simpa [length_stdWord, length_permToPackedWord] using congrArg List.length h)
  rw [← FreeMonoid.ofList_toList w, hnil]; rfl

/-- Expansion of `fqsymG R σ` inside `WQSym R` as a finite sum of monomial basis elements
`wqsymMonomial R u` over packed words `u` standardizing to `σ`. -/
theorem fqsymG_eq_sum_wqsymMonomial (R : Type*) [CommSemiring R]
    (σ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    (fqsymG R σ : WQSym R) =
      ∑ u ∈ (packedWordsOfLength σ.1).filter (fun u ↦ stdWord u.val = (permToPackedWord σ).val),
        wqsymMonomial R u := by
  refine wqsym_ext fun w ↦ ?_
  rw [coeff_fqsymG, AddSubmonoidClass.coe_finsetSum, wordSeries_coeff_sum]
  simp_rw [coeff_wqsymMonomial]
  set S := (packedWordsOfLength σ.1).filter fun u ↦ stdWord u.val = (permToPackedWord σ).val
  let pw : PackedWord := ⟨packWord w.toList, isPackedWord_packWord w.toList⟩
  have hrhs : (∑ u ∈ S, if packWord w.toList = u.val then (1 : R) else 0) =
      if pw ∈ S then 1 else 0 :=
    (Finset.sum_congr rfl fun u _ ↦
      if_congr ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩ rfl rfl).trans
        (sum_ite_eq_one_zero S pw)
  have hiff : pw ∈ S ↔ stdWord w.toList = (permToPackedWord σ).val := by
    simp only [S, Finset.mem_filter, mem_packedWordsOfLength_iff, pw, length_packWord,
      stdWord_packWord]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by
      simpa [length_stdWord, length_permToPackedWord] using congrArg List.length h, h⟩⟩
  rw [hrhs, if_congr hiff rfl rfl]

/-- Finite set of all permutations `(n, π)` of fixed size `n`. -/
def permsOfLength (n : ℕ) : Finset (Σ k : ℕ, Equiv.Perm (Fin k)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun π ↦ ⟨n, π⟩

/-- Definitional unfolding of `permsOfLength`. -/
theorem permsOfLength_def (n : ℕ) :
    permsOfLength n = (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun π ↦ ⟨n, π⟩ := by rfl

@[simp, grind =] theorem mem_permsOfLength_iff {n : ℕ} {σ : Σ k : ℕ, Equiv.Perm (Fin k)} :
    σ ∈ permsOfLength n ↔ σ.1 = n := by
  simp only [permsOfLength_def, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨π, hπ⟩ ↦ by rw [← hπ], fun h ↦ ⟨h ▸ σ.2, by rcases σ with ⟨k, π⟩; cases h; rfl⟩⟩

private noncomputable def fqsymToFinsupp (R : Type*) [CommSemiring R] (f : FQSym R) :
    (Σ n : ℕ, Equiv.Perm (Fin n)) →₀ R := by
  classical
  exact Finsupp.onFinset
    ((Finset.range ((exists_length_bound_wqsym f.val).choose + 1)).biUnion permsOfLength)
    (fun σ ↦ TauCeti.WordSeries.coeff (FreeMonoid.ofList (permToPackedWord σ).val) f.val.val)
    fun σ hσ ↦
      Finset.mem_biUnion.mpr ⟨σ.1, Finset.mem_range.mpr (by
        by_contra hge
        exact hσ ((exists_length_bound_wqsym f.val).choose_spec
          (FreeMonoid.ofList (permToPackedWord σ).val) (by
            rw [FreeMonoid.toList_ofList, length_permToPackedWord]; omega))),
        mem_permsOfLength_iff.mpr rfl⟩

private noncomputable def fqsymEquivFinsupp (R : Type*) [CommSemiring R] :
    FQSym R ≃ₗ[R] ((Σ n : ℕ, Equiv.Perm (Fin n)) →₀ R) where
  toFun := fqsymToFinsupp R
  invFun := Finsupp.linearCombination R (fqsymG R)
  left_inv f := fqsym_ext fun w ↦ by
    classical
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [AddSubmonoidClass.coe_finsetSum, wordSeries_coeff_sum, Subalgebra.coe_smul,
      TauCeti.WordSeries.coeff_smul, coeff_fqsymG_stdPermSigma, smul_eq_mul]
    rw [sum_finsupp_single_eval (fqsymToFinsupp R f) (stdPermSigma w.toList)]
    simp only [fqsymToFinsupp, Finsupp.onFinset_apply]
    exact f.property (FreeMonoid.ofList (permToPackedWord (stdPermSigma w.toList)).val) w
      (stdWord_eq_permToPackedWord w.toList ▸ stdWord_stdWord w.toList)
  right_inv g := by
    ext σ; classical
    simp only [fqsymToFinsupp, Finsupp.onFinset_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      AddSubmonoidClass.coe_finsetSum, wordSeries_coeff_sum, Subalgebra.coe_smul,
      TauCeti.WordSeries.coeff_smul, coeff_fqsymG_stdPermSigma, smul_eq_mul,
      stdPermSigma_permToPackedWord]
    exact sum_finsupp_single_eval g σ
  map_add' f₁ f₂ := by ext σ; simp [fqsymToFinsupp, TauCeti.WordSeries.coeff_add]
  map_smul' c f := by ext σ; simp [fqsymToFinsupp, TauCeti.WordSeries.coeff_smul]

/-- The fundamental-type `R`-module basis `{\mathbf{G}_\sigma}` of `FQSym R` indexed by finite
permutations `σ : Σ n : ℕ, Equiv.Perm (Fin n)`. -/
noncomputable def basisFQSymG (R : Type*) [CommSemiring R] :
    Module.Basis (Σ n : ℕ, Equiv.Perm (Fin n)) R (FQSym R) :=
  Module.Basis.ofRepr (fqsymEquivFinsupp R)

@[simp] theorem basisFQSymG_apply (R : Type*) [CommSemiring R]
    (σ : Σ n : ℕ, Equiv.Perm (Fin n)) : basisFQSymG R σ = fqsymG R σ := by
  rw [basisFQSymG, Module.Basis.coe_ofRepr]
  exact (Finsupp.linearCombination_single R (1 : R) σ).trans (one_smul R _)

@[simp] theorem basisFQSymG_repr_apply (R : Type*) [CommSemiring R] (f : FQSym R)
    (σ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    (basisFQSymG R).repr f σ =
      TauCeti.WordSeries.coeff (FreeMonoid.ofList (permToPackedWord σ).val) f.val.val := by
  change fqsymToFinsupp R f σ = _; simp [fqsymToFinsupp]

/-- Shifted-shuffle product formula in the $\mathbf{G}$-basis of `FQSym R`:
$\mathbf{G}_\sigma \mathbf{G}_\tau$ sums $\mathbf{G}_\rho$ over all permutations $\rho$ of size
`σ.1 + τ.1` whose prefix of length `σ.1` standardizes to `σ` and whose suffix standardizes to
`τ`. -/
theorem fqsymG_mul (R : Type*) [CommSemiring R] (σ τ : Σ n : ℕ, Equiv.Perm (Fin n)) :
    fqsymG R σ * fqsymG R τ =
      ∑ ρ ∈ (permsOfLength (σ.1 + τ.1)).filter
        (fun ρ ↦ stdPermSigma ((permToPackedWord ρ).val.take σ.1) = σ ∧
          stdPermSigma ((permToPackedWord ρ).val.drop σ.1) = τ),
        fqsymG R ρ := by
  classical
  refine fqsym_ext fun z ↦ ?_
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, TauCeti.WordSeries.coeff_mul_eq_sum_fin,
    AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, wordSeries_coeff_sum]
  simp_rw [coeff_fqsymG_stdPermSigma]
  set S := (permsOfLength (σ.1 + τ.1)).filter
    fun ρ ↦ stdPermSigma ((permToPackedWord ρ).val.take σ.1) = σ ∧
      stdPermSigma ((permToPackedWord ρ).val.drop σ.1) = τ
  have hρz_iff : stdPermSigma z.toList ∈ S ↔
      z.toList.length = σ.1 + τ.1 ∧ stdPermSigma (z.toList.take σ.1) = σ ∧
        stdPermSigma (z.toList.drop σ.1) = τ := by
    simp only [S, Finset.mem_filter, mem_permsOfLength_iff]
    change z.toList.length = σ.1 + τ.1 ∧ _ ↔ _
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · rw [← stdWord_eq_permToPackedWord z.toList,
        stdWord_eq_iff_stdPermSigma_eq.mp (stdWord_take z.toList σ.1)]
    · rw [← stdWord_eq_permToPackedWord z.toList,
        stdWord_eq_iff_stdPermSigma_eq.mp (stdWord_drop z.toList σ.1)]
  rw [sum_ite_eq_one_zero (R := R) S (stdPermSigma z.toList), if_congr hρz_iff rfl rfl]
  exact sum_cuts_indicator (fun ρ : Σ n : ℕ, Equiv.Perm (Fin n) ↦ ρ.1)
    (fun ρ x ↦ stdPermSigma x = ρ) σ τ z.toList fun h ↦ by
      simpa [stdPermSigma_def] using congrArg Sigma.fst h

private lemma stdWord_one_one_eq_one_two : stdWord [1, 1] = stdWord [1, 2] := by
  have h1 : ([1, 1] : List ℕ+).stdPerm = 1 := List.stdPerm_eq_one_iff.mpr (by decide)
  have h2 : ([1, 2] : List ℕ+).stdPerm = 1 := List.stdPerm_eq_one_iff.mpr (by decide)
  rw [stdWord_def, stdWord_def, h1, h2]; rfl

/-- Strict inclusion witness: over any nontrivial commutative semiring `R`,
$\mathbf{M}_{[1, 1]} \in \mathrm{WQSym}(R) \setminus \mathrm{FQSym}(R)$. -/
theorem wqsymMonomial_one_one_notMem_fqsymSubalgebra (R : Type*) [CommSemiring R] [Nontrivial R] :
    wqsymMonomial R ⟨[1, 1], isPackedWord_one_one⟩ ∉ fqsymSubalgebra R := by
  intro hmem
  have hc := hmem (FreeMonoid.ofList [1, 1]) (FreeMonoid.ofList [1, 2]) stdWord_one_one_eq_one_two
  rw [coeff_wqsymMonomial, coeff_wqsymMonomial] at hc
  have h1 : packWord [1, 1] = [1, 1] := packWord_eq_self_of_isPackedWord isPackedWord_one_one
  have h2 : packWord [1, 2] ≠ [1, 1] := by
    rw [packWord_eq_self_of_isPackedWord isPackedWord_one_two]; decide
  simp [h1, h2] at hc

private lemma stdWord_one_three_eq_one_two : stdWord [1, 3] = stdWord [1, 2] := by
  have h1 : ([1, 3] : List ℕ+).stdPerm = 1 := List.stdPerm_eq_one_iff.mpr (by decide)
  have h2 : ([1, 2] : List ℕ+).stdPerm = 1 := List.stdPerm_eq_one_iff.mpr (by decide)
  rw [stdWord_def, stdWord_def, h1, h2]; rfl

private lemma stdWord_two_one_ne_one_two : stdWord [2, 1] ≠ stdWord [1, 2] := by
  intro h
  have hperm : ([2, 1] : List ℕ+).stdPerm = ([1, 2] : List ℕ+).stdPerm :=
    eq_of_heq (Sigma.ext_iff.mp (stdWord_eq_iff_stdPermSigma_eq.mp h)).2
  have h12 : ([1, 2] : List ℕ+).stdPerm = 1 := List.stdPerm_eq_one_iff.mpr (by decide)
  have heq := congrArg (fun π : Equiv.Perm (Fin 2) ↦ π 0) hperm
  rw [h12] at heq
  have h0lt : ([2, 1] : List ℕ+).stdPerm 1 < ([2, 1] : List ℕ+).stdPerm 0 :=
    List.stdPerm_lt_of_lt (by decide)
  rw [heq] at h0lt; exact Nat.not_lt_zero _ h0lt

/-- Over any nontrivial commutative semiring `R`, `FQSym R` is noncommutative, witnessed by
$\mathbf{G}_{[1]} \mathbf{G}_{[1, 2]} \ne \mathbf{G}_{[1, 2]} \mathbf{G}_{[1]}$. -/
theorem fqsymG_noncomm (R : Type*) [CommSemiring R] [Nontrivial R] :
    fqsymG R (stdPermSigma [1]) * fqsymG R (stdPermSigma [1, 2]) ≠
      fqsymG R (stdPermSigma [1, 2]) * fqsymG R (stdPermSigma [1]) := by
  intro heq
  have hc := congrArg
    (fun x : FQSym R ↦ TauCeti.WordSeries.coeff (FreeMonoid.ofList [2, 1, 3]) x.val.val) heq
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul,
    TauCeti.WordSeries.coeff_mul_ofList, TauCeti.WordSeries.coeff_mul_ofList] at hc
  change (∑ i : Fin 4, _) = ∑ i : Fin 4, _ at hc
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hc
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, List.take_zero, List.drop_zero,
    List.take_succ_cons, List.drop_succ_cons, coeff_fqsymG_stdPermSigma] at hc
  have hl1 : stdPermSigma ([2] : List ℕ+) = stdPermSigma [1] :=
    stdWord_eq_iff_stdPermSigma_eq.mp (by rw [stdWord_singleton, stdWord_singleton])
  have hr1 : stdPermSigma ([1, 3] : List ℕ+) = stdPermSigma [1, 2] :=
    stdWord_eq_iff_stdPermSigma_eq.mp stdWord_one_three_eq_one_two
  have hn {u v : List ℕ+} (hl : u.length ≠ v.length) : stdPermSigma u ≠ stdPermSigma v :=
    fun h ↦ hl (by simpa [stdPermSigma_def] using congrArg Sigma.fst h)
  have h12 : stdPermSigma ([1] : List ℕ+) ≠ stdPermSigma [1, 2] := hn (by decide)
  have h31 : stdPermSigma ([2, 1, 3] : List ℕ+) ≠ stdPermSigma [1] := hn (by decide)
  have h32 : stdPermSigma ([2, 1, 3] : List ℕ+) ≠ stdPermSigma [1, 2] := hn (by decide)
  have h21' : stdPermSigma ([2, 1] : List ℕ+) ≠ stdPermSigma [1] := hn (by decide)
  have h22' : stdPermSigma ([2, 1] : List ℕ+) ≠ stdPermSigma [1, 2] :=
    fun h ↦ stdWord_two_one_ne_one_two (stdWord_eq_iff_stdPermSigma_eq.mpr h)
  simp [hl1, hr1, h12, h12.symm, h31, h32, h21', h22'] at hc

end FQSymSection

end WordQuasisymmetric
