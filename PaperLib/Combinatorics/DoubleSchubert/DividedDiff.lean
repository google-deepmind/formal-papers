module

public import PaperLib.Combinatorics.DoubleSchubert.CauchyMolevSagan
public import PaperLib.Combinatorics.DoubleSchubert.FinitaryPerm

/-!
# Nil-Hecke Divided Differences and Skew Divided Differences on Countable Polynomials

Develops the $S_\infty$-action `permAlgHom`, variable-splitting isomorphism `splitFinAlgEquiv`,
word-independent divided differences `divDiff S w`, left $S[x]$-linear independence of
`{divDiff S u | u ∈ S_n}`, and skew divided differences `skewDivDiff S u w` (generalized Leibniz
rule, right-descent recurrence, diagonal evaluation, and linear-factor evaluation).

## References

* Matthew J. Samuel, *A Molev-Sagan type formula for double Schubert polynomials*,
  arXiv:2401.11060 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.DoubleSchubert

open TauCeti

section PermAction
variable {S : Type*} [CommSemiring S]

variable (S) in
/-- The $S$-algebra automorphism action of $w \in S_\infty$ on $S[x_0, x_1, \dots]$. -/
noncomputable def permAlgHom (w : SymmInf) : MvPolynomial ℕ S →ₐ[S] MvPolynomial ℕ S :=
  MvPolynomial.rename (w : Equiv.Perm ℕ)

variable (S) in
lemma permAlgHom_def (w : SymmInf) : permAlgHom S w = MvPolynomial.rename (w : Equiv.Perm ℕ) := rfl

@[simp, grind =] theorem permAlgHom_X (w : SymmInf) (j : ℕ) :
    permAlgHom S w (MvPolynomial.X j) = MvPolynomial.X ((w : Equiv.Perm ℕ) j) := by
  simp [permAlgHom_def]

@[simp] theorem permAlgHom_one :
    permAlgHom S (1 : SymmInf) = AlgHom.id S (MvPolynomial ℕ S) := by ext j; simp

/-- Multiplicativity of the `permAlgHom` action on $S[x]$. -/
theorem permAlgHom_mul (u v : SymmInf) (P : MvPolynomial ℕ S) :
    permAlgHom S (u * v) P = permAlgHom S u (permAlgHom S v P) := by
  simp [permAlgHom_def, MvPolynomial.rename_rename, Function.comp_def]

/-- Composition of two `permAlgHom` algebra homomorphisms. -/
theorem permAlgHom_comp (u v : SymmInf) :
    (permAlgHom S u).comp (permAlgHom S v) = permAlgHom S (u * v) :=
  AlgHom.ext fun P ↦ (permAlgHom_mul u v P).symm

/-- Left-inverse cancellation for `permAlgHom`. -/
theorem permAlgHom_inv_mul (w : SymmInf) (P : MvPolynomial ℕ S) :
    permAlgHom S w⁻¹ (permAlgHom S w P) = P := by
  rw [← permAlgHom_mul, inv_mul_cancel, permAlgHom_one, AlgHom.id_apply]

/-- Right-inverse cancellation for `permAlgHom`. -/
theorem permAlgHom_mul_inv (w : SymmInf) (P : MvPolynomial ℕ S) :
    permAlgHom S w (permAlgHom S w⁻¹ P) = P := by
  rw [← permAlgHom_mul, mul_inv_cancel, permAlgHom_one, AlgHom.id_apply]

/-- `permAlgHom` fixes scalar polynomials `MvPolynomial.C c`. -/
theorem permAlgHom_C (w : SymmInf) (c : S) :
    permAlgHom S w (MvPolynomial.C c) = MvPolynomial.C c := by simp [permAlgHom_def]

/-- Action of a simple reflection $s_i$ via `permAlgHom` swaps variables $x_i$ and $x_{i+1}$. -/
theorem permAlgHom_simpleReflection (i : ℕ) (P : MvPolynomial ℕ S) :
    permAlgHom S (simpleReflection i) P = MvPolynomial.rename (Equiv.swap i (i + 1)) P := by
  rw [permAlgHom_def, coe_simpleReflection]

@[simp] theorem permAlgHom_simpleReflection_self (i : ℕ) (P : MvPolynomial ℕ S) :
    permAlgHom S (simpleReflection i) (permAlgHom S (simpleReflection i) P) = P := by
  rw [← permAlgHom_mul, simpleReflection_mul_self, permAlgHom_one, AlgHom.id_apply]

/-- If $w \in S_\infty$ fixes every variable in `P.vars`, then `permAlgHom S w P = P`. -/
theorem permAlgHom_eq_self_of_notMem_vars {w : SymmInf} {P : MvPolynomial ℕ S}
    (hfix : ∀ i ∈ P.vars, (w : Equiv.Perm ℕ) i = i) : permAlgHom S w P = P :=
  MvPolynomial.hom_congr_vars (f₁ := (permAlgHom S w).toRingHom) (f₂ := RingHom.id _)
    (RingHom.ext fun _ ↦ by simp) (fun i hi _ ↦ by simp [permAlgHom_X, hfix i hi]) rfl

end PermAction

section SplitFinEquiv

/-- Equivalence splitting $\mathbb{N}$ into $\mathrm{Fin}\,n$ and $\{k \mid n \le k\}$. -/
def splitFinEquiv (n : ℕ) : Fin n ⊕ {k : ℕ // n ≤ k} ≃ ℕ where
  toFun := Sum.elim Fin.val Subtype.val
  invFun k := if h : k < n then Sum.inl ⟨k, h⟩ else Sum.inr ⟨k, Nat.le_of_not_lt h⟩
  left_inv x := by cases x with | inl p => simp [p.isLt] | inr p => simp [Nat.not_lt.mpr p.property]
  right_inv k := by by_cases hk : k < n <;> simp [hk]

@[simp, grind =] theorem splitFinEquiv_inl (n : ℕ) (i : Fin n) :
    splitFinEquiv n (Sum.inl i) = i.val := rfl

@[simp, grind =] theorem splitFinEquiv_inr (n : ℕ) (k : {k : ℕ // n ≤ k}) :
    splitFinEquiv n (Sum.inr k) = k.val := rfl

/-- Inverse image of $k < n$ under `splitFinEquiv n` lies in the left summand. -/
theorem splitFinEquiv_symm_of_lt {n k : ℕ} (hk : k < n) :
    (splitFinEquiv n).symm k = Sum.inl ⟨k, hk⟩ := dite_eq_left hk

/-- Inverse image of $n \le k$ under `splitFinEquiv n` lies in the right summand. -/
theorem splitFinEquiv_symm_of_ge {n k : ℕ} (hk : n ≤ k) :
    (splitFinEquiv n).symm k = Sum.inr ⟨k, hk⟩ := dite_eq_right (Nat.not_lt.mpr hk)

end SplitFinEquiv

section SplitFinSemiring
variable (S : Type*) [CommSemiring S]

/-- Splitting isomorphism $S[x_0, x_1, \dots] \simeq_S S[x_{\ge n}][x_0, \dots, x_{n-1}]$. -/
noncomputable def splitFinAlgEquiv (n : ℕ) :
    MvPolynomial ℕ S ≃ₐ[S] MvPolynomial (Fin n) (MvPolynomial {k : ℕ // n ≤ k} S) :=
  (MvPolynomial.renameEquiv S (splitFinEquiv n).symm).trans
    (MvPolynomial.sumAlgEquiv S (Fin n) {k : ℕ // n ≤ k})

lemma splitFinAlgEquiv_def (n : ℕ) : splitFinAlgEquiv S n =
    (MvPolynomial.renameEquiv S (splitFinEquiv n).symm).trans
      (MvPolynomial.sumAlgEquiv S (Fin n) {k : ℕ // n ≤ k}) := rfl

@[simp] theorem splitFinAlgEquiv_X_of_lt {n i : ℕ} (hi : i < n) :
    splitFinAlgEquiv S n (MvPolynomial.X i) = MvPolynomial.X ⟨i, hi⟩ := by
  simp [splitFinAlgEquiv_def, splitFinEquiv_symm_of_lt hi]

@[simp] theorem splitFinAlgEquiv_X_of_ge {n k : ℕ} (hk : n ≤ k) :
    splitFinAlgEquiv S n (MvPolynomial.X k) = MvPolynomial.C (MvPolynomial.X ⟨k, hk⟩) := by
  simp [splitFinAlgEquiv_def, splitFinEquiv_symm_of_ge hk]

@[simp] theorem splitFinAlgEquiv_C (n : ℕ) (c : S) :
    splitFinAlgEquiv S n (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
  simp [splitFinAlgEquiv_def]

@[simp, grind =] theorem splitFinAlgEquiv_symm_X (n : ℕ) (i : Fin n) :
    (splitFinAlgEquiv S n).symm (MvPolynomial.X i) = MvPolynomial.X i.val := by
  simp [splitFinAlgEquiv_def]

@[simp, grind =] theorem splitFinAlgEquiv_symm_C_X (n : ℕ) (k : {k : ℕ // n ≤ k}) :
    (splitFinAlgEquiv S n).symm (MvPolynomial.C (MvPolynomial.X k)) = MvPolynomial.X k.val := by
  simp [splitFinAlgEquiv_def]

variable {S} in
/-- Compatibility of `splitFinAlgEquiv S n` with the $S_n$-action `permAlgHom`. -/
theorem splitFinAlgEquiv_permAlgHom {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n)
    (P : MvPolynomial ℕ S) :
    splitFinAlgEquiv S n (permAlgHom S w P) =
      MvPolynomial.rename (symmSubgroupEquivPermFin n ⟨w, hw⟩) (splitFinAlgEquiv S n P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, permAlgHom_X]; congr 1
    by_cases hi : i < n
    · rw [splitFinAlgEquiv_X_of_lt S (apply_lt_of_mem_symmSubgroup hw hi),
        splitFinAlgEquiv_X_of_lt S hi, MvPolynomial.rename_X]; rfl
    · have hge : n ≤ i := Nat.le_of_not_lt hi
      rw [mem_symmSubgroup_iff.mp hw i hge, splitFinAlgEquiv_X_of_ge S hge, MvPolynomial.rename_C]

end SplitFinSemiring

section SplitFinRing
variable {S : Type*} [CommRing S]

/-- Compatibility of `splitFinAlgEquiv S n` with adjacent divided differences. -/
theorem splitFinAlgEquiv_adjNatDivDiff {n : ℕ} (r : Fin (n - 1)) (P : MvPolynomial ℕ S) :
    splitFinAlgEquiv S n (adjNatDivDiff S r.val P) =
      PaperLib.MvPolynomial.adjDividedDiff (MvPolynomial {k : ℕ // n ≤ k} S) r
        (splitFinAlgEquiv S n P) := by
  symm; rw [PaperLib.MvPolynomial.adjDividedDiff_eq_iff]
  have hmul := congrArg (splitFinAlgEquiv S n) (mul_adjNatDivDiff (S := S) r.val P)
  rw [map_mul, map_sub, map_sub, splitFinAlgEquiv_X_of_lt S (by omega),
    splitFinAlgEquiv_X_of_lt S (by omega)] at hmul
  have hmem : simpleReflection r.val ∈ symmSubgroup n :=
    (simpleReflection_mem_symmSubgroup_iff r.val n).mpr (by omega)
  have hperm := splitFinAlgEquiv_permAlgHom hmem P
  rw [permAlgHom_simpleReflection, show symmSubgroupEquivPermFin n ⟨simpleReflection r.val, hmem⟩ =
      TauCeti.BraidGroup.transposition r from ofPermFin_injective n <| by
    rw [ofPermFin_symmSubgroupEquivPermFin, ← TauCeti.permCoxeterSystem_simple,
      ofPermFin_simple]] at hperm
  rwa [show (⟨r.val, by omega⟩ : Fin n) = TauCeti.BraidGroup.strand r from
      Fin.ext (TauCeti.BraidGroup.val_strand r).symm,
    show (⟨r.val + 1, by omega⟩ : Fin n) = TauCeti.BraidGroup.strandSucc r from
      Fin.ext (TauCeti.BraidGroup.val_strandSucc r).symm, hperm] at hmul

private lemma splitFinAlgEquiv_prod_map_adjNatDivDiff {n : ℕ} (L : List ℕ)
    (hL : ∀ i ∈ L, i + 1 < n) (P : MvPolynomial ℕ S) :
    splitFinAlgEquiv S n (((L.map (adjNatDivDiff S)).prod) P) =
      (((L.pmap (fun i hi ↦ (⟨i, Nat.lt_sub_of_add_lt hi⟩ : Fin (n - 1))) hL).map
        (PaperLib.MvPolynomial.adjDividedDiff (MvPolynomial {k : ℕ // n ≤ k} S))).prod)
          (splitFinAlgEquiv S n P) := by
  induction L generalizing P with
  | nil => simp
  | cons i L ih =>
    simp only [List.pmap_cons, List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [splitFinAlgEquiv_adjNatDivDiff ⟨i, Nat.lt_sub_of_add_lt (hL i (List.mem_cons_self ..))⟩,
      ih (fun j hj ↦ hL j (List.mem_cons_of_mem i hj)) P]

private lemma prod_map_adjNatDivDiff_eq_splitFinAlgEquiv {n : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup n) {L : List ℕ} (hprod : wordProd L = w)
    (hlen : L.length = coxeterLength w) (P : MvPolynomial ℕ S) :
    splitFinAlgEquiv S n (((L.map (adjNatDivDiff S)).prod) P) =
      PaperLib.MvPolynomial.permDividedDiff (MvPolynomial {k : ℕ // n ≤ k} S)
        (symmSubgroupEquivPermFin n ⟨w, hw⟩) (splitFinAlgEquiv S n P) := by
  obtain ⟨L₀, hL₀_prod, _, hL₀_bd⟩ := exists_reduced_word_of_mem_symmSubgroup hw
  have hL_bd : ∀ i ∈ L, i + 1 < n := fun i hi ↦
    hL₀_bd i (mem_of_wordProd_eq_of_reduced (hprod ▸ hlen) (hL₀_prod.trans hprod.symm) hi)
  let ω : List (Fin (n - 1)) := L.pmap (fun i hi ↦ ⟨i, Nat.lt_sub_of_add_lt hi⟩) hL_bd
  have hω_map : ω.map Fin.val = L := by
    clear hprod hlen hL₀_prod hL₀_bd; induction L <;> simp_all [ω]
  have hω_prod : (TauCeti.permCoxeterSystem n).wordProd ω =
      symmSubgroupEquivPermFin n ⟨w, hw⟩ := ofPermFin_injective n <| by
    rw [ofPermFin_wordProd, hω_map, hprod, ofPermFin_symmSubgroupEquivPermFin]
  rw [splitFinAlgEquiv_prod_map_adjNatDivDiff L hL_bd P, ← hω_prod,
    PaperLib.MvPolynomial.permDividedDiff_wordProd (by
      rw [CoxeterSystem.IsReduced, hω_prod, ← coxeterLength_eq_permCoxeterSystem_length hw,
        ← hlen, List.length_pmap])]

end SplitFinRing

section DivDiff

/-- Canonical finiteness instance for `symmSubgroup n` via `symmSubgroupEquivPermFin n`. -/
noncomputable instance instFintypeSymmSubgroup (n : ℕ) : Fintype (symmSubgroup n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n)) (symmSubgroupEquivPermFin n).symm.toEquiv

variable {S : Type*} [CommRing S]

variable (S) in
/-- The divided-difference operator $\partial^w : S[x] \to_S S[x]$ along any reduced word. -/
noncomputable def divDiff (w : SymmInf) : MvPolynomial ℕ S →ₗ[S] MvPolynomial ℕ S :=
  ((Classical.choose (exists_reduced_word w)).map (adjNatDivDiff S)).prod

variable (S) in
lemma divDiff_def (w : SymmInf) :
    divDiff S w = ((Classical.choose (exists_reduced_word w)).map (adjNatDivDiff S)).prod := rfl

/-- Word independence: for any reduced word `L` of `w`,
`divDiff S w = (L.map (adjNatDivDiff S)).prod`. -/
theorem divDiff_eq_prod_of_reduced {w : SymmInf} {L : List ℕ} (hprod : wordProd L = w)
    (hlen : L.length = coxeterLength w) : divDiff S w = (L.map (adjNatDivDiff S)).prod := by
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  have hch := Classical.choose_spec (exists_reduced_word w)
  apply LinearMap.ext; intro P; apply (splitFinAlgEquiv S n).injective
  rw [divDiff_def, prod_map_adjNatDivDiff_eq_splitFinAlgEquiv hw hch.1 hch.2,
    prod_map_adjNatDivDiff_eq_splitFinAlgEquiv hw hprod hlen]

/-- Bridge between `divDiff S w` and `PaperLib.MvPolynomial.permDividedDiff` on `Fin n`. -/
theorem splitFinAlgEquiv_divDiff {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n)
    (P : MvPolynomial ℕ S) :
    splitFinAlgEquiv S n (divDiff S w P) =
      PaperLib.MvPolynomial.permDividedDiff (MvPolynomial {k : ℕ // n ≤ k} S)
        (symmSubgroupEquivPermFin n ⟨w, hw⟩) (splitFinAlgEquiv S n P) := by
  have hch := Classical.choose_spec (exists_reduced_word w)
  rw [divDiff_def, prod_map_adjNatDivDiff_eq_splitFinAlgEquiv hw hch.1 hch.2]

/-- Left `MvPolynomial ℕ S`-linear independence of `{divDiff S u | u ∈ symmSubgroup n}`. -/
theorem eq_zero_of_sum_lmul_divDiff_eq_zero {n : ℕ} {P : symmSubgroup n → MvPolynomial ℕ S}
    (hsum : (∑ u : symmSubgroup n,
        Algebra.lmul S (MvPolynomial ℕ S) (P u) * divDiff S u.val) = 0) :
    ∀ u : symmSubgroup n, P u = 0 := by
  let R' := MvPolynomial {k : ℕ // n ≤ k} S; let φ := symmSubgroupEquivPermFin n
  let Q : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R' :=
    fun σ ↦ splitFinAlgEquiv S n (P (φ.symm σ))
  have hQ : (∑ σ : Equiv.Perm (Fin n), Algebra.lmul R' (MvPolynomial (Fin n) R') (Q σ) *
      PaperLib.MvPolynomial.permDividedDiff R' σ) = 0 := by
    apply LinearMap.ext; intro g
    have he0 := congrArg (splitFinAlgEquiv S n)
      (LinearMap.congr_fun hsum ((splitFinAlgEquiv S n).symm g))
    rw [LinearMap.zero_apply, map_zero, LinearMap.sum_apply, map_sum] at he0
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    refine (Equiv.sum_comp φ.toEquiv fun σ ↦
      (Algebra.lmul R' (MvPolynomial (Fin n) R') (Q σ) *
        PaperLib.MvPolynomial.permDividedDiff R' σ) g).symm.trans
      ((Finset.sum_congr rfl fun u _ ↦ ?_).trans he0)
    change splitFinAlgEquiv S n (P (φ.symm (φ u))) *
        PaperLib.MvPolynomial.permDividedDiff R' (φ u) g =
      splitFinAlgEquiv S n (P u * divDiff S u.val ((splitFinAlgEquiv S n).symm g))
    rw [φ.symm_apply_apply, map_mul, splitFinAlgEquiv_divDiff u.property,
      (splitFinAlgEquiv S n).apply_symm_apply]
  have hQ0 := PaperLib.MvPolynomial.eq_zero_of_sum_lmul_comp_permDividedDiff_eq_zero hQ
  intro u; exact (splitFinAlgEquiv S n).injective <| by simpa [Q, φ] using hQ0 (φ u)

@[simp] theorem divDiff_one : divDiff S 1 = 1 := by
  rw [divDiff_eq_prod_of_reduced (L := []) wordProd_nil coxeterLength_one.symm]; rfl

@[simp] theorem divDiff_simpleReflection (i : ℕ) :
    divDiff S (simpleReflection i) = adjNatDivDiff S i := by
  rw [divDiff_eq_prod_of_reduced (L := [i]) (wordProd_singleton i)
    (by simp [coxeterLength_simpleReflection]), List.map_singleton, List.prod_singleton]

private lemma exists_common_symmSubgroup (u v : SymmInf) :
    ∃ n, u ∈ symmSubgroup n ∧ v ∈ symmSubgroup n := by
  obtain ⟨n₁, hu⟩ := exists_mem_symmSubgroup u; obtain ⟨n₂, hv⟩ := exists_mem_symmSubgroup v
  exact ⟨max n₁ n₂, symmSubgroup_mono (le_max_left _ _) hu, symmSubgroup_mono (le_max_right _ _) hv⟩

private lemma length_symmSubgroup_mul {n : ℕ} {u v : SymmInf} (hu : u ∈ symmSubgroup n)
    (hv : v ∈ symmSubgroup n) : (TauCeti.permCoxeterSystem n).length
      (symmSubgroupEquivPermFin n ⟨u, hu⟩ * symmSubgroupEquivPermFin n ⟨v, hv⟩) =
      coxeterLength (u * v) := by
  rw [← map_mul, show (⟨u, hu⟩ * ⟨v, hv⟩ : symmSubgroup n) = ⟨u * v, mul_mem hu hv⟩ from rfl,
    ← coxeterLength_eq_permCoxeterSystem_length (mul_mem hu hv)]

/-- Length-additive multiplicativity $\partial^u \circ \partial^v = \partial^{u v}$. -/
theorem divDiff_mul_of_length_add {u v : SymmInf}
    (h : coxeterLength (u * v) = coxeterLength u + coxeterLength v) :
    divDiff S u * divDiff S v = divDiff S (u * v) := by
  obtain ⟨n, hu, hv⟩ := exists_common_symmSubgroup u v
  apply LinearMap.ext; intro P; apply (splitFinAlgEquiv S n).injective
  rw [mul_apply_eq_comp, splitFinAlgEquiv_divDiff hu, splitFinAlgEquiv_divDiff hv,
    ← mul_apply_eq_comp, PaperLib.MvPolynomial.permDividedDiff_mul_of_length_add (by
      rw [length_symmSubgroup_mul hu hv, ← coxeterLength_eq_permCoxeterSystem_length hu,
        ← coxeterLength_eq_permCoxeterSystem_length hv, h]), ← map_mul,
    show (⟨u, hu⟩ * ⟨v, hv⟩ : symmSubgroup n) = ⟨u * v, mul_mem hu hv⟩ from rfl,
    ← splitFinAlgEquiv_divDiff (mul_mem hu hv)]

/-- Pointwise form of `divDiff_mul_of_length_add`. -/
theorem divDiff_mul_of_length_add_apply {u v : SymmInf}
    (h : coxeterLength (u * v) = coxeterLength u + coxeterLength v) (P : MvPolynomial ℕ S) :
    divDiff S u (divDiff S v P) = divDiff S (u * v) P := by
  rw [← mul_apply_eq_comp, divDiff_mul_of_length_add h]

/-- Non-reduced vanishing $\partial^u \circ \partial^v = 0$ when $\ell(u v) < \ell(u) + \ell(v)$. -/
theorem divDiff_mul_eq_zero_of_length_lt {u v : SymmInf}
    (h : coxeterLength (u * v) < coxeterLength u + coxeterLength v) :
    divDiff S u * divDiff S v = 0 := by
  obtain ⟨n, hu, hv⟩ := exists_common_symmSubgroup u v
  apply LinearMap.ext; intro P; apply (splitFinAlgEquiv S n).injective
  rw [mul_apply_eq_comp, splitFinAlgEquiv_divDiff hu, splitFinAlgEquiv_divDiff hv,
    ← mul_apply_eq_comp, PaperLib.MvPolynomial.permDividedDiff_mul_eq_zero_of_length_lt (by
      rw [length_symmSubgroup_mul hu hv, ← coxeterLength_eq_permCoxeterSystem_length hu,
        ← coxeterLength_eq_permCoxeterSystem_length hv]; exact h),
    LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- Pointwise form of `divDiff_mul_eq_zero_of_length_lt`. -/
theorem divDiff_mul_eq_zero_of_length_lt_apply {u v : SymmInf}
    (h : coxeterLength (u * v) < coxeterLength u + coxeterLength v) (P : MvPolynomial ℕ S) :
    divDiff S u (divDiff S v P) = 0 := by
  rw [← mul_apply_eq_comp, divDiff_mul_eq_zero_of_length_lt h, LinearMap.zero_apply]

private lemma prod_map_adjNatDivDiff_eq_zero_of_lt_length (L : List ℕ) :
    ∀ {P : MvPolynomial ℕ S}, P.totalDegree < L.length →
      ((L.map (adjNatDivDiff S)).prod) P = 0 := by
  induction L using List.reverseRecOn with
  | nil => intro _ hP; exact absurd hP (Nat.not_lt_zero _)
  | append_singleton L i ih =>
    intro P hP; rw [List.length_append, List.length_singleton] at hP
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      mul_apply_eq_comp]
    rcases eq_or_ne L.length 0 with h0 | hpos
    · rw [h0] at hP; rw [List.length_eq_zero_iff.mp h0, List.map_nil, List.prod_nil,
        one_apply_eq_self, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          (by omega : P.totalDegree = 0), adjNatDivDiff_C]
    · have hdeg := PaperLib.MvPolynomial.totalDegree_swapDividedDiff_le
        (R := S) (Nat.ne_of_lt (Nat.lt_succ_self i)) P
      rw [← adjNatDivDiff_def] at hdeg; exact ih (by omega)

/-- Degree annihilation: if `P.totalDegree < coxeterLength w`, then `divDiff S w P = 0`. -/
theorem divDiff_eq_zero_of_totalDegree_lt {w : SymmInf} {P : MvPolynomial ℕ S}
    (hP : P.totalDegree < coxeterLength w) : divDiff S w P = 0 :=
  prod_map_adjNatDivDiff_eq_zero_of_lt_length _
    ((Classical.choose_spec (exists_reduced_word w)).2.symm ▸ hP)

private lemma prod_map_adjNatDivDiff_mul_of_vars_ge {n : ℕ} (L : List ℕ)
    (hbd : ∀ i ∈ L, i + 1 < n) {P : MvPolynomial ℕ S} (hP : ∀ i ∈ P.vars, n ≤ i)
    (Q : MvPolynomial ℕ S) :
    ((L.map (adjNatDivDiff S)).prod) (P * Q) = P * ((L.map (adjNatDivDiff S)).prod) Q := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [ih (fun j hj ↦ hbd j (List.mem_cons_of_mem i hj))]
    have hi : i + 1 < n := hbd i (List.mem_cons_self ..)
    exact adjNatDivDiff_mul_of_swap_eq i (by
      rw [← permAlgHom_simpleReflection]; exact permAlgHom_eq_self_of_notMem_vars fun k hk ↦
        simpleReflection_apply_of_ne (by have := hP k hk; omega) (by have := hP k hk; omega)) _

/-- Variable-disjoint linearity: if $w \in S_n$ and all variables of $P$ are $\ge n$, then
$\partial^w(P Q) = P \partial^w(Q)$. -/
theorem divDiff_mul_of_vars_ge {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n)
    {P : MvPolynomial ℕ S} (hP : ∀ i ∈ P.vars, n ≤ i) (Q : MvPolynomial ℕ S) :
    divDiff S w (P * Q) = P * divDiff S w Q := by
  obtain ⟨L, hprod, hlen, hbd⟩ := exists_reduced_word_of_mem_symmSubgroup hw
  rw [divDiff_eq_prod_of_reduced hprod hlen]; exact prod_map_adjNatDivDiff_mul_of_vars_ge L hbd hP Q

/-- Variable-disjoint vanishing: if $w \in S_n$ is non-identity and all variables of $P$ are
$\ge n$, then $\partial^w(P) = 0$. -/
theorem divDiff_eq_zero_of_vars_ge {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n) (hne : w ≠ 1)
    {P : MvPolynomial ℕ S} (hP : ∀ i ∈ P.vars, n ≤ i) : divDiff S w P = 0 := by
  have h0 : divDiff S w (1 : MvPolynomial ℕ S) = 0 := divDiff_eq_zero_of_totalDegree_lt <| by
    rw [MvPolynomial.totalDegree_one]
    exact Nat.pos_of_ne_zero (mt coxeterLength_eq_zero_iff.mp hne)
  simpa [h0] using divDiff_mul_of_vars_ge hw hP (1 : MvPolynomial ℕ S)

end DivDiff

section SkewDivDiff
variable {S : Type*} [CommRing S]

variable (S) in
/-- Word-indexed skew divided-difference operator $\delta_u^L : S[x] \to_S S[x]$. -/
noncomputable def wordSkewDivDiff (L : List ℕ) :
    SymmInf → MvPolynomial ℕ S →ₗ[S] MvPolynomial ℕ S :=
  L.foldl (fun F i u ↦ if coxeterLength (u * simpleReflection i) < coxeterLength u then
      F u * adjNatDivDiff S i +
        F (u * simpleReflection i) * (permAlgHom S (simpleReflection i)).toLinearMap
    else F u * adjNatDivDiff S i) (fun u ↦ @ite _ (u = 1) (Classical.propDecidable _) 1 0)

variable (S) in
lemma wordSkewDivDiff_def (L : List ℕ) :
    wordSkewDivDiff S L = L.foldl (fun F i u ↦
      if coxeterLength (u * simpleReflection i) < coxeterLength u then F u * adjNatDivDiff S i +
          F (u * simpleReflection i) * (permAlgHom S (simpleReflection i)).toLinearMap
      else F u * adjNatDivDiff S i) (fun u ↦ @ite _ (u = 1) (Classical.propDecidable _) 1 0) := rfl

@[simp] theorem wordSkewDivDiff_nil (u : SymmInf) [Decidable (u = 1)] :
    wordSkewDivDiff S [] u = if u = 1 then 1 else 0 := by
  by_cases h : u = 1 <;> simp [wordSkewDivDiff_def, h]

/-- One-step right-append recurrence for `wordSkewDivDiff`. -/
theorem wordSkewDivDiff_append_singleton (L : List ℕ) (i : ℕ) (u : SymmInf) :
    wordSkewDivDiff S (L ++ [i]) u =
      if coxeterLength (u * simpleReflection i) < coxeterLength u then
        wordSkewDivDiff S L u * adjNatDivDiff S i +
          wordSkewDivDiff S L (u * simpleReflection i) *
            (permAlgHom S (simpleReflection i)).toLinearMap
      else wordSkewDivDiff S L u * adjNatDivDiff S i := by
  rw [wordSkewDivDiff_def, List.foldl_concat]; rfl

/-- Vanishing of `wordSkewDivDiff S L u` when $L$ is supported below $n$ and $u \notin S_n$. -/
theorem wordSkewDivDiff_eq_zero_of_not_mem {n : ℕ} {L : List ℕ}
    (hL : ∀ i ∈ L, i + 1 < n) {u : SymmInf} (hu : u ∉ symmSubgroup n) :
    wordSkewDivDiff S L u = 0 := by
  classical
  induction L using List.reverseRecOn generalizing u with
  | nil => rw [wordSkewDivDiff_nil, ite_eq_right_iff]; exact fun h1 ↦ absurd (h1 ▸ one_mem _) hu
  | append_singleton L i ih =>
    rw [wordSkewDivDiff_append_singleton]
    have hL' : ∀ j ∈ L, j + 1 < n := fun j hj ↦ hL j (List.mem_append_left [i] hj)
    have hi : simpleReflection i ∈ symmSubgroup n :=
      (simpleReflection_mem_symmSubgroup_iff i n).mpr (hL i (List.mem_append_right L (by simp)))
    have hui : u * simpleReflection i ∉ symmSubgroup n :=
      fun hmem ↦ hu (by simpa [mul_assoc] using mul_mem hmem hi)
    split_ifs <;> simp [ih hL' hu, ih hL' hui]

/-- Generalized word Leibniz formula along any word $L$ supported below $n$. -/
theorem prod_adjNatDivDiff_mul_eq_sum {n : ℕ} {L : List ℕ} (hL : ∀ i ∈ L, i + 1 < n)
    (P Q : MvPolynomial ℕ S) :
    ((L.map (adjNatDivDiff S)).prod) (P * Q) =
      ∑ u : symmSubgroup n, divDiff S u.val P * wordSkewDivDiff S L u.val Q := by
  classical
  induction L using List.reverseRecOn generalizing P Q with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_apply_eq_self, wordSkewDivDiff_nil]
    rw [Fintype.sum_eq_single (1 : symmSubgroup n)]
    · simp
    · intro u hu; simp [show (u : SymmInf) ≠ 1 from fun h ↦ hu (Subtype.ext h)]
  | append_singleton L i ih =>
    have hL' : ∀ j ∈ L, j + 1 < n := fun j hj ↦ hL j (List.mem_append_left [i] hj)
    let si : symmSubgroup n := ⟨simpleReflection i,
      (simpleReflection_mem_symmSubgroup_iff i n).mpr (hL i (List.mem_append_right L (by simp)))⟩
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      mul_apply_eq_comp, adjNatDivDiff_mul_symm, map_add, ih hL' P (adjNatDivDiff S i Q),
      ih hL' (adjNatDivDiff S i P) _, ← permAlgHom_simpleReflection]
    have hsplit : (∑ v : symmSubgroup n, divDiff S v.val (adjNatDivDiff S i P) *
          wordSkewDivDiff S L v.val (permAlgHom S (simpleReflection i) Q)) =
        ∑ u : symmSubgroup n, if coxeterLength
            (u.val * simpleReflection i) < coxeterLength u.val then
          divDiff S u.val P * (wordSkewDivDiff S L (u.val * simpleReflection i) *
            (permAlgHom S (simpleReflection i)).toLinearMap) Q else 0 := by
      refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans (Equiv.sum_comp (Equiv.mulRight si) _)
      have hvsi : ((Equiv.mulRight si v : symmSubgroup n) : SymmInf) = v.val * simpleReflection i :=
        rfl
      have hvsi2 : v.val * simpleReflection i * simpleReflection i = v.val := by
        rw [mul_assoc, simpleReflection_mul_self, mul_one]
      rw [hvsi, hvsi2, ← divDiff_simpleReflection (S := S) i]
      by_cases hlt : coxeterLength v.val < coxeterLength (v.val * simpleReflection i)
      · rw [ite_eq_left hlt, divDiff_mul_of_length_add_apply (by
          rw [coxeterLength_simpleReflection]
          exact coxeterLength_mul_simpleReflection_of_lt
            (coxeterLength_lt_mul_simpleReflection_iff.mp hlt))]; rfl
      · have hgt := (lt_or_gt_of_ne ((v.val : Equiv.Perm ℕ).injective.ne (Nat.lt_succ_self i).ne))
          |>.elim (fun h1 ↦ absurd (coxeterLength_lt_mul_simpleReflection_iff.mpr h1) hlt)
          coxeterLength_mul_simpleReflection_lt_iff.mpr
        rw [ite_eq_right hlt, divDiff_mul_eq_zero_of_length_lt_apply
          (by rw [coxeterLength_simpleReflection]; omega), zero_mul]
    rw [hsplit, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [wordSkewDivDiff_append_singleton]; split_ifs <;> simp [mul_apply_eq_comp, mul_add]

/-- Word independence of `wordSkewDivDiff` across reduced words of the same permutation $w$. -/
theorem wordSkewDivDiff_eq_of_wordProd_eq_of_reduced {w : SymmInf} {L₁ L₂ : List ℕ}
    (hp₁ : wordProd L₁ = w) (hl₁ : L₁.length = coxeterLength w)
    (hp₂ : wordProd L₂ = w) (hl₂ : L₂.length = coxeterLength w) (u : SymmInf) :
    wordSkewDivDiff S L₁ u = wordSkewDivDiff S L₂ u := by
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  obtain ⟨L₀, hp₀, _, hbd₀⟩ := exists_reduced_word_of_mem_symmSubgroup hw
  have hbd₁ : ∀ i ∈ L₁, i + 1 < n := fun i hi ↦
    hbd₀ i (mem_of_wordProd_eq_of_reduced (hp₁ ▸ hl₁) (hp₀.trans hp₁.symm) hi)
  have hbd₂ : ∀ i ∈ L₂, i + 1 < n := fun i hi ↦
    hbd₀ i (mem_of_wordProd_eq_of_reduced (hp₂ ▸ hl₂) (hp₀.trans hp₂.symm) hi)
  by_cases hu : u ∈ symmSubgroup n
  · apply LinearMap.ext; intro Q
    have hcoeff : ∀ v : symmSubgroup n,
        wordSkewDivDiff S L₁ v.val Q - wordSkewDivDiff S L₂ v.val Q = 0 := by
      refine eq_zero_of_sum_lmul_divDiff_eq_zero (n := n) (LinearMap.ext fun P ↦ ?_)
      have h1 := prod_adjNatDivDiff_mul_eq_sum (S := S) hbd₁ P Q
      have h2 := prod_adjNatDivDiff_mul_eq_sum (S := S) hbd₂ P Q
      rw [← divDiff_eq_prod_of_reduced hp₁ hl₁] at h1
      rw [← divDiff_eq_prod_of_reduced hp₂ hl₂] at h2
      rw [LinearMap.sum_apply, LinearMap.zero_apply, Finset.sum_congr rfl fun v _ ↦ by
          change (wordSkewDivDiff S L₁ v.val Q - wordSkewDivDiff S L₂ v.val Q) * divDiff S v.val P =
            divDiff S v.val P * wordSkewDivDiff S L₁ v.val Q -
              divDiff S v.val P * wordSkewDivDiff S L₂ v.val Q
          ring,
        Finset.sum_sub_distrib, ← h1, ← h2, sub_self]
    exact sub_eq_zero.mp (hcoeff ⟨u, hu⟩)
  · rw [wordSkewDivDiff_eq_zero_of_not_mem hbd₁ hu, wordSkewDivDiff_eq_zero_of_not_mem hbd₂ hu]

variable (S) in
/-- The skew divided-difference operator $\partial_u^w : S[x] \to_S S[x]$. -/
noncomputable def skewDivDiff (u w : SymmInf) : MvPolynomial ℕ S →ₗ[S] MvPolynomial ℕ S :=
  wordSkewDivDiff S (Classical.choose (exists_reduced_word w)) u

variable (S) in
lemma skewDivDiff_def (u w : SymmInf) :
    skewDivDiff S u w = wordSkewDivDiff S (Classical.choose (exists_reduced_word w)) u := rfl

/-- Evaluation of `skewDivDiff S u w` along any reduced word `L` for `w`. -/
theorem skewDivDiff_eq_wordSkewDivDiff_of_reduced (u : SymmInf) {w : SymmInf} {L : List ℕ}
    (hprod : wordProd L = w) (hlen : L.length = coxeterLength w) :
    skewDivDiff S u w = wordSkewDivDiff S L u :=
  have hch := Classical.choose_spec (exists_reduced_word w)
  wordSkewDivDiff_eq_of_wordProd_eq_of_reduced hch.1 hch.2 hprod hlen u

/-- Skew divided-difference operator $\partial_u^1$ at $w = 1$. -/
theorem skewDivDiff_one_right (u : SymmInf) [Decidable (u = 1)] :
    skewDivDiff S u 1 = if u = 1 then 1 else 0 := by
  rw [skewDivDiff_eq_wordSkewDivDiff_of_reduced u wordProd_nil coxeterLength_one.symm,
    wordSkewDivDiff_nil]

@[simp] theorem skewDivDiff_one_one : skewDivDiff S 1 1 = 1 := by
  classical
  rw [skewDivDiff_one_right, ite_eq_left rfl]

/-- Vanishing of $\partial_u^1$ when $u \ne 1$. -/
theorem skewDivDiff_one_right_of_ne {u : SymmInf} (hu : u ≠ 1) : skewDivDiff S u 1 = 0 := by
  classical
  rw [skewDivDiff_one_right, ite_eq_right hu]

/-- Support finiteness: if $w \in S_n$ and $u \notin S_n$, then $\partial_u^w = 0$. -/
theorem skewDivDiff_eq_zero_of_not_mem_symmSubgroup {n : ℕ} {u w : SymmInf}
    (hw : w ∈ symmSubgroup n) (hu : u ∉ symmSubgroup n) : skewDivDiff S u w = 0 := by
  obtain ⟨L, hprod, hlen, hbd⟩ := exists_reduced_word_of_mem_symmSubgroup hw
  rw [skewDivDiff_eq_wordSkewDivDiff_of_reduced u hprod hlen]
  exact wordSkewDivDiff_eq_zero_of_not_mem hbd hu

private lemma wordSkewDivDiff_eq_zero_of_length_lt (L : List ℕ) :
    ∀ u : SymmInf, L.length < coxeterLength u → wordSkewDivDiff S L u = 0 := by
  classical
  induction L using List.reverseRecOn with
  | nil => intro u hlt; rw [wordSkewDivDiff_nil, ite_eq_right fun h ↦ by simp [h] at hlt]
  | append_singleton L i ih =>
    intro u hlt; rw [List.length_append, List.length_singleton] at hlt
    rw [wordSkewDivDiff_append_singleton]; split_ifs with hdesc
    · have := coxeterLength_mul_simpleReflection_of_gt
        (coxeterLength_mul_simpleReflection_lt_iff.mp hdesc)
      rw [ih u (by omega), ih (u * simpleReflection i) (by omega), zero_mul, zero_mul, add_zero]
    · rw [ih u (by omega), zero_mul]

/-- Length vanishing: if $\ell(w) < \ell(u)$, then $\partial_u^w = 0$. -/
theorem skewDivDiff_eq_zero_of_length_lt {u w : SymmInf}
    (h : coxeterLength w < coxeterLength u) : skewDivDiff S u w = 0 := by
  have hch := Classical.choose_spec (exists_reduced_word w)
  rw [skewDivDiff_def]; exact wordSkewDivDiff_eq_zero_of_length_lt _ u (hch.2.symm ▸ h)

/-- Right-descent recurrence for $\partial_u^w$ at any $i$ with $\ell(w s_i) < \ell(w)$. -/
theorem skewDivDiff_rec_of_rightDescent {u w : SymmInf} {i : ℕ}
    (hi : coxeterLength (w * simpleReflection i) < coxeterLength w) :
    skewDivDiff S u w =
      if coxeterLength (u * simpleReflection i) < coxeterLength u then
        skewDivDiff S u (w * simpleReflection i) * adjNatDivDiff S i +
          skewDivDiff S (u * simpleReflection i) (w * simpleReflection i) *
            (permAlgHom S (simpleReflection i)).toLinearMap
      else skewDivDiff S u (w * simpleReflection i) * adjNatDivDiff S i := by
  obtain ⟨L', hL'_prod, hL'_len⟩ := exists_reduced_word (w * simpleReflection i)
  have hlen_add := coxeterLength_mul_simpleReflection_add_one_of_gt
    (coxeterLength_mul_simpleReflection_lt_iff.mp hi)
  rw [skewDivDiff_eq_wordSkewDivDiff_of_reduced u (L := L' ++ [i]) (by
      rw [wordProd_append, wordProd_singleton, hL'_prod, mul_assoc, simpleReflection_mul_self,
        mul_one]) (by simp [hL'_len, hlen_add]),
    wordSkewDivDiff_append_singleton,
    skewDivDiff_eq_wordSkewDivDiff_of_reduced u hL'_prod hL'_len,
    skewDivDiff_eq_wordSkewDivDiff_of_reduced (u * simpleReflection i) hL'_prod hL'_len]

/-- Generalized Leibniz formula $\partial^w(P Q) = \sum_{u \in S_n} \partial^u(P) \partial_u^w(Q)$
for $w \in S_n$. -/
theorem divDiff_mul_eq_sum {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n)
    (P Q : MvPolynomial ℕ S) :
    divDiff S w (P * Q) = ∑ u : symmSubgroup n, divDiff S u.val P * skewDivDiff S u.val w Q := by
  obtain ⟨L, hprod, hlen, hbd⟩ := exists_reduced_word_of_mem_symmSubgroup hw
  rw [divDiff_eq_prod_of_reduced hprod hlen, prod_adjNatDivDiff_mul_eq_sum hbd]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [skewDivDiff_eq_wordSkewDivDiff_of_reduced u.val hprod hlen]

/-- At $u = 1$, $\partial_1^w = \partial^w$. -/
theorem skewDivDiff_one_left (w : SymmInf) : skewDivDiff S 1 w = divDiff S w := by
  have hL : ∀ L : List ℕ, wordSkewDivDiff S L 1 = (L.map (adjNatDivDiff S)).prod := by
    intro L; induction L using List.reverseRecOn with
    | nil =>
      have : Decidable ((1 : SymmInf) = 1) := isTrue rfl
      rw [wordSkewDivDiff_nil, ite_eq_left rfl]; rfl
    | append_singleton L i ih =>
      rw [wordSkewDivDiff_append_singleton,
        ite_eq_right (by simp [coxeterLength_simpleReflection]), ih,
        List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  obtain ⟨L, hprod, hlen⟩ := exists_reduced_word w
  rw [skewDivDiff_eq_wordSkewDivDiff_of_reduced 1 hprod hlen,
    divDiff_eq_prod_of_reduced hprod hlen, hL]

private lemma skewDivDiff_apply_one_aux :
    ∀ (k : ℕ) (w u : SymmInf) [Decidable (u = w)], coxeterLength w = k →
      skewDivDiff S u w 1 = if u = w then 1 else 0
  | 0, w, u, _, hk => by
    obtain rfl : w = 1 := coxeterLength_eq_zero_iff.mp hk
    by_cases hu : u = 1
    · subst hu; rw [skewDivDiff_one_one, ite_eq_left rfl]; rfl
    · rw [skewDivDiff_one_right_of_ne hu, ite_eq_right hu, LinearMap.zero_apply]
  | k + 1, w, u, _, hk => by
    obtain ⟨i, hi⟩ := exists_rightDescent_of_ne_one (w := w) (fun h ↦ by simp [h] at hk)
    rw [skewDivDiff_rec_of_rightDescent hi]
    by_cases hdesc : coxeterLength (u * simpleReflection i) < coxeterLength u
    · rw [ite_eq_left hdesc, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        adjNatDivDiff_one, map_zero, zero_add, AlgHom.toLinearMap_apply, map_one]
      classical
      rw [skewDivDiff_apply_one_aux k (w * simpleReflection i) (u * simpleReflection i) (by
        have := coxeterLength_mul_simpleReflection_add_one_of_gt
          (coxeterLength_mul_simpleReflection_lt_iff.mp hi); omega)]
      have heq := (mul_left_injective (simpleReflection i)).eq_iff (a := u) (b := w)
      by_cases huw : u = w <;> [rw [ite_eq_left (heq.mpr huw), ite_eq_left huw];
        rw [ite_eq_right (mt heq.mp huw), ite_eq_right huw]]
    · rw [ite_eq_right hdesc, mul_apply_eq_comp, adjNatDivDiff_one, map_zero,
        ite_eq_right fun (h : u = w) ↦ hdesc (h ▸ hi)]

/-- Evaluation at $1$: $\partial_u^w(1) = \delta_{u, w}$. -/
theorem skewDivDiff_apply_one (u w : SymmInf) [Decidable (u = w)] :
    skewDivDiff S u w 1 = if u = w then 1 else 0 :=
  skewDivDiff_apply_one_aux (coxeterLength w) w u rfl

/-- Evaluation at scalar constants $C(c)$. -/
theorem skewDivDiff_apply_C (u w : SymmInf) [Decidable (u = w)] (c : S) :
    skewDivDiff S u w (MvPolynomial.C c) = if u = w then MvPolynomial.C c else 0 := by
  have hsmul : (MvPolynomial.C c : MvPolynomial ℕ S) = c • 1 := by
    rw [Algebra.smul_def, mul_one]; rfl
  rw [hsmul, map_smul, skewDivDiff_apply_one]
  by_cases h : u = w <;> [rw [ite_eq_left h, ite_eq_left h, ← hsmul];
    rw [ite_eq_right h, ite_eq_right h, smul_zero]]

private lemma skewDivDiff_self_aux :
    ∀ (k : ℕ) (w : SymmInf) (Q : MvPolynomial ℕ S), coxeterLength w = k →
      skewDivDiff S w w Q = permAlgHom S w Q
  | 0, w, Q, hk => by
    obtain rfl : w = 1 := coxeterLength_eq_zero_iff.mp hk
    rw [show skewDivDiff S (1 : SymmInf) 1 = 1 from skewDivDiff_one_one]; simp
  | k + 1, w, Q, hk => by
    obtain ⟨i, hi⟩ := exists_rightDescent_of_ne_one (w := w) (fun h ↦ by simp [h] at hk)
    rw [skewDivDiff_rec_of_rightDescent hi, ite_eq_left hi, LinearMap.add_apply, mul_apply_eq_comp,
      skewDivDiff_eq_zero_of_length_lt hi, LinearMap.zero_apply, zero_add, mul_apply_eq_comp,
      AlgHom.toLinearMap_apply, skewDivDiff_self_aux k (w * simpleReflection i) _ (by
        have := coxeterLength_mul_simpleReflection_add_one_of_gt
          (coxeterLength_mul_simpleReflection_lt_iff.mp hi); omega),
      ← permAlgHom_mul, mul_assoc, simpleReflection_mul_self, mul_one]

/-- Diagonal skew operator: $\partial_w^w(Q) = w(Q)$. -/
theorem skewDivDiff_self (w : SymmInf) (Q : MvPolynomial ℕ S) :
    skewDivDiff S w w Q = permAlgHom S w Q := skewDivDiff_self_aux (coxeterLength w) w Q rfl

/-- Right-ascent step for $\partial_u^w$ when $\ell(w s_i) > \ell(w)$ and
$\ell(u s_i) > \ell(u)$. -/
theorem skewDivDiff_mul_simpleReflection_of_lt {u w : SymmInf} {i : ℕ}
    (hw : coxeterLength w < coxeterLength (w * simpleReflection i))
    (hu : coxeterLength u < coxeterLength (u * simpleReflection i)) :
    skewDivDiff S u (w * simpleReflection i) = skewDivDiff S u w * adjNatDivDiff S i := by
  have hdesc : coxeterLength (w * simpleReflection i * simpleReflection i) <
      coxeterLength (w * simpleReflection i) := by simpa [mul_assoc] using hw
  rw [skewDivDiff_rec_of_rightDescent hdesc, ite_eq_right (not_lt.mpr hu.le), mul_assoc,
    simpleReflection_mul_self, mul_one]

private lemma swapPerm_mul_simpleReflection (i r q : ℕ) :
    swapPerm i q * simpleReflection r = simpleReflection r *
      swapPerm ((simpleReflection r : Equiv.Perm ℕ) i) ((simpleReflection r : Equiv.Perm ℕ) q) := by
  ext x
  have hsr y : (simpleReflection r : Equiv.Perm ℕ) ((simpleReflection r : Equiv.Perm ℕ) y) = y := by
    rw [coe_simpleReflection, Equiv.swap_apply_self]
  simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_swapPerm]
  by_cases hx : x = (simpleReflection r : Equiv.Perm ℕ) i
  · subst hx; rw [hsr, Equiv.swap_apply_left, Equiv.swap_apply_left, hsr]
  · by_cases hxq : x = (simpleReflection r : Equiv.Perm ℕ) q
    · subst hxq; rw [hsr, Equiv.swap_apply_right, Equiv.swap_apply_right, hsr]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (by rw [← h, hsr]))
        (fun h ↦ hxq (by rw [← h, hsr])), Equiv.swap_apply_of_ne_of_ne hx hxq]

private lemma eq_mul_swapPerm_conj {w u : SymmInf} {r a b : ℕ} :
    w * simpleReflection r = u * simpleReflection r *
        swapPerm ((simpleReflection r : Equiv.Perm ℕ) a) ((simpleReflection r : Equiv.Perm ℕ) b) ↔
      w = u * swapPerm a b := by
  rw [mul_assoc u, ← swapPerm_mul_simpleReflection, ← mul_assoc,
    (mul_left_injective (simpleReflection r)).eq_iff]

private lemma swap_lt_iff_of_ne_swap {r a b : ℕ} (hne : swapPerm a b ≠ simpleReflection r) :
    (Equiv.swap r (r + 1) a < Equiv.swap r (r + 1) b ↔ a < b) := by
  have hnot : ¬ (a = r ∧ b = r + 1) ∧ ¬ (a = r + 1 ∧ b = r) :=
    ⟨fun ⟨ha, hb⟩ ↦ by subst ha hb; exact hne rfl,
     fun ⟨ha, hb⟩ ↦ by subst ha hb; exact hne (swapPerm_comm _ _)⟩
  simp only [Equiv.swap_apply_def]; split_ifs <;> omega

private lemma swapPerm_eq_simpleReflection_iff {i q r : ℕ} (hqi : q ≠ i) :
    swapPerm i q = simpleReflection r ↔ (i = r ∧ q = r + 1) ∨ (i = r + 1 ∧ q = r) := by
  constructor
  · intro hsr; have hval := congrArg (fun x : SymmInf ↦ (x : Equiv.Perm ℕ) i) hsr
    have hi : i = r ∨ i = r + 1 := by
      by_contra h; push Not at h
      rw [swapPerm_apply_left, simpleReflection_apply_of_ne h.1 h.2] at hval; exact hqi hval
    rcases hi with rfl | rfl
    · exact Or.inl ⟨rfl, by simpa [swapPerm_apply_left, simpleReflection_apply_self] using hval⟩
    · exact Or.inr ⟨rfl, by simpa [swapPerm_apply_left, simpleReflection_apply_succ] using hval⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact swapPerm_comm _ _]

private lemma swapPerm_eq_simpleReflection_of_length_add_one {u : SymmInf} {a b r : ℕ}
    (hab : a ≠ b) (hlen : coxeterLength (u * swapPerm a b) = coxeterLength u + 1)
    (hstep : coxeterLength u < coxeterLength (u * simpleReflection r))
    (hr : coxeterLength (u * swapPerm a b * simpleReflection r) <
      coxeterLength (u * swapPerm a b)) : swapPerm a b = simpleReflection r := by
  suffices hlt : ∀ {x y : ℕ}, x < y → coxeterLength (u * swapPerm x y) = coxeterLength u + 1 →
      coxeterLength (u * swapPerm x y * simpleReflection r) < coxeterLength (u * swapPerm x y) →
      swapPerm x y = simpleReflection r from (lt_or_gt_of_ne hab).elim (fun h1 ↦ hlt h1 hlen hr)
    (fun h2 ↦ by rw [swapPerm_comm] at hlen hr ⊢; exact hlt h2 hlen hr)
  intro x y hxy hlen' hr'
  obtain ⟨huxy, hnobet⟩ := (coxeterLength_mul_swapPerm_eq_add_one_iff hxy u).mp hlen'
  have hur := coxeterLength_lt_mul_simpleReflection_iff.mp hstep
  have hwr : (u : Equiv.Perm ℕ) (Equiv.swap x y (r + 1)) < (u : Equiv.Perm ℕ) (Equiv.swap x y r) :=
    by simpa [Subgroup.coe_mul, Equiv.Perm.coe_mul, coe_swapPerm] using
      coxeterLength_mul_simpleReflection_lt_iff.mp hr'
  by_cases hrx : r = x
  · subst hrx; by_cases hr1y : r + 1 = y; · subst hr1y; rfl
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) hr1y] at hwr
      exact False.elim (hnobet _ (Nat.lt_succ_self r) (by omega) ⟨hur, hwr⟩)
  · by_cases hry : r = y
    · subst hry; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        at hwr; exact False.elim (lt_asymm huxy (hur.trans hwr))
    · by_cases hr1x : r + 1 = x
      · subst hr1x; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hrx hry] at hwr
        exact False.elim (lt_asymm huxy (hwr.trans hur))
      · by_cases hr1y : r + 1 = y
        · subst hr1y; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hrx hry] at hwr
          exact False.elim (hnobet r (by omega) (by omega) ⟨hwr, hur⟩)
        · rw [Equiv.swap_apply_of_ne_of_ne hrx hry, Equiv.swap_apply_of_ne_of_ne hr1x hr1y] at hwr
          exact False.elim (lt_asymm hur hwr)

private lemma adjNatDivDiff_X_sub_C (r i : ℕ) (c : S) :
    adjNatDivDiff S r (MvPolynomial.X i - MvPolynomial.C c) =
      if i = r then 1 else if i = r + 1 then -1 else 0 := by
  rw [map_sub, adjNatDivDiff_C, sub_zero]
  by_cases hir : i = r; · subst hir; simp
  · rw [ite_eq_right hir]; by_cases hir1 : i = r + 1; · subst hir1; simp
    · rw [ite_eq_right hir1, adjNatDivDiff_X_of_ne hir hir1]

private lemma skewDivDiff_adjNatDivDiff_X_sub_C_eq_zero {u w' : SymmInf} (huw' : u ≠ w')
    (r i : ℕ) (c : S) :
    skewDivDiff S u w' (adjNatDivDiff S r (MvPolynomial.X i - MvPolynomial.C c)) = 0 := by
  classical
  rw [adjNatDivDiff_X_sub_C]; split_ifs
  · simp [skewDivDiff_apply_one, huw']
  · have hneg1 : (-1 : MvPolynomial ℕ S) = (-1 : S) • 1 := by simp
    rw [hneg1, map_smul, skewDivDiff_apply_one, ite_eq_right huw', smul_zero]
  · simp

private lemma skewDivDiff_apply_X_sub_C_aux :
    ∀ (k : ℕ) (w u : SymmInf) (i : ℕ) (c : S), coxeterLength w = k →
      (∀ q : ℕ, q ≠ i → coxeterLength w = coxeterLength u + 1 → w = u * swapPerm i q →
        skewDivDiff S u w (MvPolynomial.X i - MvPolynomial.C c) = if i < q then 1 else -1) ∧
      (w ≠ u → (∀ q : ℕ, q ≠ i → coxeterLength w = coxeterLength u + 1 →
        w ≠ u * swapPerm i q) → skewDivDiff S u w (MvPolynomial.X i - MvPolynomial.C c) = 0)
  | 0, w, u, i, c, hk => by
    obtain rfl : w = 1 := coxeterLength_eq_zero_iff.mp hk
    exact ⟨fun _ _ hlen _ ↦ by simp at hlen,
      fun hne _ ↦ LinearMap.congr_fun (skewDivDiff_one_right_of_ne hne.symm) _⟩
  | k + 1, w, u, i, c, hk => by
    by_cases hwu : w = u; · subst hwu; exact ⟨fun _ _ _ _ ↦ by omega, fun h _ ↦ absurd rfl h⟩
    by_cases hlt : coxeterLength w < coxeterLength u
    · exact ⟨fun _ _ _ _ ↦ by omega,
        fun _ _ ↦ LinearMap.congr_fun (skewDivDiff_eq_zero_of_length_lt hlt) _⟩
    obtain ⟨r, hr⟩ := exists_rightDescent_of_ne_one (w := w) (fun h ↦ by simp [h] at hk)
    have hgt := coxeterLength_mul_simpleReflection_lt_iff.mp hr
    have hlen' : coxeterLength (w * simpleReflection r) = k := by
      have := coxeterLength_mul_simpleReflection_add_one_of_gt hgt; omega
    by_cases hdesc : coxeterLength (u * simpleReflection r) < coxeterLength u
    · have huw' : u ≠ w * simpleReflection r := fun h ↦ by
        have := h ▸ hdesc; rw [mul_assoc, simpleReflection_mul_self, mul_one] at this; omega
      have hlen_u' := coxeterLength_mul_simpleReflection_add_one_of_gt
        (coxeterLength_mul_simpleReflection_lt_iff.mp hdesc)
      have hw'ne : w * simpleReflection r ≠ u * simpleReflection r := fun heq ↦
        hwu (by simpa [mul_assoc] using congrArg (· * simpleReflection r) heq)
      have ih := skewDivDiff_apply_X_sub_C_aux k (w * simpleReflection r)
        (u * simpleReflection r) ((simpleReflection r : Equiv.Perm ℕ) i) c hlen'
      rw [skewDivDiff_rec_of_rightDescent hr, ite_eq_left hdesc, LinearMap.add_apply,
        mul_apply_eq_comp, mul_apply_eq_comp, skewDivDiff_adjNatDivDiff_X_sub_C_eq_zero huw',
        zero_add, AlgHom.toLinearMap_apply, map_sub, permAlgHom_X, permAlgHom_C]
      refine ⟨fun q hqne hlen_eq hweq ↦ ?_, fun _ hnot ↦ ih.2 hw'ne fun q' hq'ne _ hw'eq ↦ ?_⟩
      · let q' := (simpleReflection r : Equiv.Perm ℕ) q
        have hw'eq := (eq_mul_swapPerm_conj (r := r)).mpr hweq
        have hne_sr : swapPerm ((simpleReflection r : Equiv.Perm ℕ) i) q' ≠ simpleReflection r :=
          fun heq ↦ by rw [heq, mul_assoc, simpleReflection_mul_self, mul_one] at hw'eq
                       exact huw' hw'eq.symm
        rw [ih.1 q' ((simpleReflection r : Equiv.Perm ℕ).injective.ne hqne) (by omega) hw'eq]
        have hord : i < q ↔ (simpleReflection r : Equiv.Perm ℕ) i < q' := by
          simpa [coe_simpleReflection, q', Equiv.swap_apply_self] using
            swap_lt_iff_of_ne_swap hne_sr
        by_cases hlt' : i < q <;> [rw [ite_eq_left hlt', ite_eq_left (hord.mp hlt')];
          rw [ite_eq_right hlt', ite_eq_right (mt hord.mpr hlt')]]
      · refine hnot ((simpleReflection r : Equiv.Perm ℕ) q')
          (fun h ↦ hq'ne (by rw [← h, coe_simpleReflection, Equiv.swap_apply_self])) (by omega) ?_
        exact (eq_mul_swapPerm_conj (r := r)).mp
          (by rwa [coe_simpleReflection, Equiv.swap_apply_self])
    · have hstep : coxeterLength u < coxeterLength (u * simpleReflection r) :=
        (lt_or_gt_of_ne ((u : Equiv.Perm ℕ).injective.ne (Nat.lt_succ_self r).ne)).elim
          coxeterLength_lt_mul_simpleReflection_iff.mpr
          fun h2 ↦ absurd (coxeterLength_mul_simpleReflection_lt_iff.mpr h2) hdesc
      rw [skewDivDiff_rec_of_rightDescent hr, ite_eq_right hdesc, mul_apply_eq_comp]
      by_cases huw' : u = w * simpleReflection r
      · have hw_eq : w = u * simpleReflection r := by simp [huw', mul_assoc]
        rw [adjNatDivDiff_X_sub_C]; refine ⟨fun q hqne _ hweq ↦ ?_, fun _ hnot ↦ ?_⟩
        · have hsr := (swapPerm_eq_simpleReflection_iff hqne).mp
            (mul_left_cancel (a := u) (hweq.symm.trans hw_eq))
          classical
          rcases hsr with ⟨rfl, rfl⟩ | ⟨hir1, rfl⟩
          · rw [ite_eq_left rfl, huw', skewDivDiff_apply_one, ite_eq_left rfl,
              ite_eq_left (Nat.lt_succ_self i)]
          · have hneg1 : (-1 : MvPolynomial ℕ S) = (-1 : S) • 1 := by simp
            rw [hir1, ite_eq_right (by omega : q + 1 ≠ q), ite_eq_left rfl, hneg1, map_smul, huw',
              skewDivDiff_apply_one, ite_eq_left rfl, ← hneg1, ite_eq_right (by omega)]
        · have hlen_w : coxeterLength w = coxeterLength u + 1 := by
            simpa [hw_eq] using coxeterLength_mul_simpleReflection_of_lt
              (coxeterLength_lt_mul_simpleReflection_iff.mp hstep)
          by_cases hir : i = r
          · subst hir; exact absurd hw_eq (hnot (i + 1) (Nat.succ_ne_self i) hlen_w)
          · rw [ite_eq_right hir]; by_cases hir1 : i = r + 1
            · subst hir1; exact absurd (by rw [hw_eq, simpleReflection_def, swapPerm_comm])
                (hnot r (by omega) hlen_w)
            · rw [ite_eq_right hir1, map_zero]
      · rw [skewDivDiff_adjNatDivDiff_X_sub_C_eq_zero huw']
        refine ⟨fun q hqne hlen_eq hweq ↦ ?_, fun _ _ ↦ rfl⟩
        have hsr := swapPerm_eq_simpleReflection_of_length_add_one hqne.symm (hweq ▸ hlen_eq) hstep
          (by rw [← hweq]; exact coxeterLength_mul_simpleReflection_lt_iff.mpr hgt)
        exact False.elim (huw' (by
          simpa [hsr, mul_assoc] using (congrArg (· * simpleReflection r) hweq).symm))

/-- Linear-factor evaluation at a cover $w = u t_{i, q}$ with $\ell(w) = \ell(u) + 1$:
$\partial_u^{u t_{i, q}}(x_i - c) = \mathrm{sgn}(q - i)$. -/
theorem skewDivDiff_mul_swapPerm_apply_X_sub_C {u : SymmInf} {i q : ℕ} (hqi : q ≠ i)
    (hlen : coxeterLength (u * swapPerm i q) = coxeterLength u + 1) (c : S) :
    skewDivDiff S u (u * swapPerm i q) (MvPolynomial.X i - MvPolynomial.C c) =
      if i < q then 1 else -1 :=
  (skewDivDiff_apply_X_sub_C_aux (coxeterLength (u * swapPerm i q))
    (u * swapPerm i q) u i c rfl).1 q hqi hlen rfl

/-- Linear-factor vanishing away from $w = u$ and $1$-step transposition covers $u t_{i, q}$. -/
theorem skewDivDiff_apply_X_sub_C_eq_zero {u w : SymmInf} {i : ℕ} (c : S) (hne : w ≠ u)
    (hnot : ∀ q : ℕ, q ≠ i → coxeterLength w = coxeterLength u + 1 → w ≠ u * swapPerm i q) :
    skewDivDiff S u w (MvPolynomial.X i - MvPolynomial.C c) = 0 :=
  (skewDivDiff_apply_X_sub_C_aux (coxeterLength w) w u i c rfl).2 hne hnot

/-- Base change commutes with `divDiff`. -/
theorem map_divDiff {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂] (ψ : S₁ →+* S₂)
    (w : SymmInf) (P : MvPolynomial ℕ S₁) :
    MvPolynomial.map ψ (divDiff S₁ w P) = divDiff S₂ w (MvPolynomial.map ψ P) := by
  obtain ⟨L, hprod, hlen⟩ := exists_reduced_word w
  rw [divDiff_eq_prod_of_reduced hprod hlen, divDiff_eq_prod_of_reduced hprod hlen]
  clear hprod hlen
  induction L generalizing P with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [map_adjNatDivDiff, ih]

/-- Base change commutes with `skewDivDiff`. -/
theorem map_skewDivDiff {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂] (ψ : S₁ →+* S₂)
    (u w : SymmInf) (P : MvPolynomial ℕ S₁) :
    MvPolynomial.map ψ (skewDivDiff S₁ u w P) = skewDivDiff S₂ u w (MvPolynomial.map ψ P) := by
  classical
  obtain ⟨L, hprod, hlen⟩ := exists_reduced_word w
  rw [skewDivDiff_eq_wordSkewDivDiff_of_reduced u hprod hlen,
    skewDivDiff_eq_wordSkewDivDiff_of_reduced u hprod hlen]
  clear hprod hlen
  induction L using List.reverseRecOn generalizing u P with
  | nil => rw [wordSkewDivDiff_nil, wordSkewDivDiff_nil]; split_ifs <;> simp
  | append_singleton _ _ ih =>
    rw [wordSkewDivDiff_append_singleton, wordSkewDivDiff_append_singleton]
    split_ifs
    · simp only [LinearMap.add_apply, mul_apply_eq_comp, AlgHom.toLinearMap_apply, map_add]
      rw [ih, ih, map_adjNatDivDiff, permAlgHom_def, permAlgHom_def, MvPolynomial.map_rename]
    · simp only [mul_apply_eq_comp]
      rw [ih, map_adjNatDivDiff]

end SkewDivDiff

section Witnesses

/-- Concrete witness over `ℤ`: $\partial^{s_0}(x_0^2) = x_0 + x_1 \neq 0$. -/
theorem divDiff_int_X_zero_sq : divDiff ℤ (simpleReflection 0)
    (MvPolynomial.X 0 ^ 2 : MvPolynomial ℕ ℤ) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [divDiff_simpleReflection, adjNatDivDiff_eq_iff, map_pow, MvPolynomial.rename_X,
    Equiv.swap_apply_left]; ring

/-- Concrete non-vanishing witness over `ℤ` for `divDiff`. -/
theorem divDiff_int_simpleReflection_zero_ne_zero :
    divDiff ℤ (simpleReflection 0) (MvPolynomial.X 0 ^ 2 : MvPolynomial ℕ ℤ) ≠ 0 := by
  rw [divDiff_int_X_zero_sq]; intro h0
  have h1 := congrArg (MvPolynomial.eval fun _ ↦ (1 : ℤ)) h0; simp at h1

/-- Concrete skew witness over `ℤ`: $\partial_1^{s_0}(x_0^2) = x_0 + x_1$. -/
theorem skewDivDiff_int_simpleReflection_zero : skewDivDiff ℤ 1 (simpleReflection 0)
    (MvPolynomial.X 0 ^ 2 : MvPolynomial ℕ ℤ) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [skewDivDiff_one_left, divDiff_int_X_zero_sq]

/-- Concrete diagonal skew witness over `ℤ`: $\partial_{s_0}^{s_0}(x_0) = x_1$. -/
theorem skewDivDiff_int_simpleReflection_zero_self : skewDivDiff ℤ (simpleReflection 0)
    (simpleReflection 0) (MvPolynomial.X 0 : MvPolynomial ℕ ℤ) = MvPolynomial.X 1 := by
  rw [skewDivDiff_self, permAlgHom_X, simpleReflection_apply_self]

end Witnesses

end Combinatorics.DoubleSchubert
