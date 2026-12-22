module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Borel

/-!
# Chevalley Standard Parabolic Subgroups and Flag Zariski Topologies

Under standard Lean axioms, affine Zariski topology on tuples of $d \times d$ matrices over a
field $K$, standard
parabolic subgroups of a split semisimple Chevalley datum `TauCeti.DynkinType.ChevalleyDatum`, and
induced and coinduced Zariski topologies on group-point tuples and multiple, $n$-tuple, and double
flag spaces, together with left-translation homeomorphisms and open quotient/projection maps.

## Main declarations

- `TauCeti.MatrixTupleZariski.evalPoint`, `TauCeti.MatrixTupleZariski.topology`,
  `TauCeti.MatrixTupleZariski.isClosed_iff_exists_zeroLocus`,
  `TauCeti.MatrixTupleZariski.isOpen_principal`,
  `TauCeti.MatrixTupleZariski.continuous_of_polynomial_coords`,
  `TauCeti.MatrixTupleZariski.continuous_leftMul`,
  `TauCeti.MatrixTupleZariski.continuous_rightMul`,
  `TauCeti.MatrixTupleZariski.continuous_inv_mul_pair_gl`,
  `TauCeti.MatrixTupleZariski.isOpenMap_castLE`,
  `TauCeti.MatrixTupleZariski.discreteTopology_of_finite`,
  `TauCeti.MatrixTupleZariski.topology_one_one_rat_witness`
- `TauCeti.DynkinType.negSimpleIndex`, `TauCeti.DynkinType.ChevalleyDatum.standardParabolic`,
  `TauCeti.DynkinType.ChevalleyDatum.pointsTupleTopology`,
  `TauCeti.DynkinType.ChevalleyDatum.multipleFlagTopology`,
  `TauCeti.DynkinType.ChevalleyDatum.flagTupleTopology`,
  `TauCeti.DynkinType.ChevalleyDatum.doubleFlagTopology`,
  `TauCeti.DynkinType.ChevalleyDatum.multipleFlagLeftMulHomeomorph`,
  `TauCeti.DynkinType.ChevalleyDatum.flagTupleLeftMulHomeomorph`,
  `TauCeti.DynkinType.ChevalleyDatum.doubleFlagLeftMulHomeomorph`,
  `TauCeti.DynkinType.ChevalleyDatum.isOpenMap_multipleFlagQuotient`,
  `TauCeti.DynkinType.ChevalleyDatum.isOpenMap_multipleFlagParabolicQuotient`,
  `TauCeti.DynkinType.ChevalleyDatum.isOpenMap_flagTupleParabolicQuotient`,
  `TauCeti.DynkinType.ChevalleyDatum.isOpenMap_pointsTupleCastLE`,
  `TauCeti.DynkinType.ChevalleyDatum.isOpenMap_multipleFlagCastLE`,
  `TauCeti.DynkinType.ChevalleyDatum.isOpenMap_flagTupleCastLE`
-/

@[expose] public section

open scoped MatrixGroups

/-! ### Canonical Affine Zariski Topology on Matrix Tuples -/

namespace TauCeti.MatrixTupleZariski

/-- The prime ideal in $K[X_{k, r, c}]$ given by the kernel of evaluation at a tuple of
$d \times d$ matrices over a field $K$. -/
noncomputable def evalPoint (d n : ℕ) (K : Type*) [Field K]
    (M : Fin n → Matrix (Fin d) (Fin d) K) :
    PrimeSpectrum (MvPolynomial (Fin n × Fin d × Fin d) K) :=
  ⟨RingHom.ker (MvPolynomial.eval fun p : Fin n × Fin d × Fin d ↦ M p.1 p.2.1 p.2.2),
    RingHom.ker_isPrime _⟩

/-- Definitional unfolding of `evalPoint`. -/
theorem evalPoint_def (d n : ℕ) (K : Type*) [Field K]
    (M : Fin n → Matrix (Fin d) (Fin d) K) :
    evalPoint d n K M =
      ⟨RingHom.ker (MvPolynomial.eval fun p : Fin n × Fin d × Fin d ↦ M p.1 p.2.1 p.2.2),
        RingHom.ker_isPrime _⟩ := rfl

/-- A polynomial lies in the prime ideal `evalPoint d n K M` if and only if it vanishes at `M`. -/
@[simp]
theorem mem_evalPoint_asIdeal (d n : ℕ) (K : Type*) [Field K]
    (M : Fin n → Matrix (Fin d) (Fin d) K) (f : MvPolynomial (Fin n × Fin d × Fin d) K) :
    f ∈ (evalPoint d n K M).asIdeal ↔
      MvPolynomial.eval (fun p : Fin n × Fin d × Fin d ↦ M p.1 p.2.1 p.2.2) f = 0 := Iff.rfl

/-- The canonical affine Zariski topology on tuples of $n$ matrices of size $d \times d$ over a
field $K$, induced from $\mathrm{Spec}(K[X_{k, r, c}])$ along `evalPoint`. -/
@[instance_reducible]
noncomputable def topology (d n : ℕ) (K : Type*) [Field K] :
    TopologicalSpace (Fin n → Matrix (Fin d) (Fin d) K) :=
  TopologicalSpace.induced (evalPoint d n K) inferInstance

/-- Definitional unfolding of `topology`. -/
theorem topology_def (d n : ℕ) (K : Type*) [Field K] :
    topology d n K = TopologicalSpace.induced (evalPoint d n K) inferInstance := rfl

/-- A subset of matrix tuples is closed in `topology d n K` if and only if it is the common
zero locus of a set of polynomials in $K[X_{k, r, c}]$. -/
theorem isClosed_iff_exists_zeroLocus {d n : ℕ} {K : Type*} [Field K]
    {s : Set (Fin n → Matrix (Fin d) (Fin d) K)} :
    @IsClosed _ (topology d n K) s ↔
      ∃ S : Set (MvPolynomial (Fin n × Fin d × Fin d) K),
        s = {M | ∀ f ∈ S, MvPolynomial.eval (fun p ↦ M p.1 p.2.1 p.2.2) f = 0} := by
  let : TopologicalSpace (Fin n → Matrix (Fin d) (Fin d) K) := topology d n K
  rw [topology_def, isClosed_induced_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [PrimeSpectrum.isClosed_iff_zeroLocus] at hu
    rcases hu with ⟨S, rfl⟩
    exact ⟨S, by ext M; simp [PrimeSpectrum.mem_zeroLocus, Set.subset_def]⟩
  · rintro ⟨S, rfl⟩
    exact ⟨PrimeSpectrum.zeroLocus S, PrimeSpectrum.isClosed_zeroLocus S,
      by ext M; simp [PrimeSpectrum.mem_zeroLocus, Set.subset_def]⟩

/-- The principal non-vanishing locus $\{M \mid f(M) \neq 0\}$ of a polynomial
$f \in K[X_{k, r, c}]$ is open in `topology d n K`. -/
theorem isOpen_principal {d n : ℕ} {K : Type*} [Field K]
    (f : MvPolynomial (Fin n × Fin d × Fin d) K) :
    @IsOpen _ (topology d n K)
      {M : Fin n → Matrix (Fin d) (Fin d) K |
        MvPolynomial.eval (fun p ↦ M p.1 p.2.1 p.2.2) f ≠ 0} := by
  let : TopologicalSpace (Fin n → Matrix (Fin d) (Fin d) K) := topology d n K
  rw [← isClosed_compl_iff, isClosed_iff_exists_zeroLocus]
  exact ⟨{f}, by ext M; simp⟩

/-- Any map between matrix-tuple spaces whose entries are polynomial functions of the input
entries is continuous for the affine Zariski topologies. -/
theorem continuous_of_polynomial_coords {d m n : ℕ} {K : Type*} [Field K]
    (Φ : (Fin m → Matrix (Fin d) (Fin d) K) → (Fin n → Matrix (Fin d) (Fin d) K))
    (P : Fin n → Fin d → Fin d → MvPolynomial (Fin m × Fin d × Fin d) K)
    (hΦ : ∀ M k r c,
      Φ M k r c = MvPolynomial.eval (fun p ↦ M p.1 p.2.1 p.2.2) (P k r c)) :
    @Continuous _ _ (topology d m K) (topology d n K) Φ := by
  let : TopologicalSpace (Fin m → Matrix (Fin d) (Fin d) K) := topology d m K
  let : TopologicalSpace (Fin n → Matrix (Fin d) (Fin d) K) := topology d n K
  rw [continuous_iff_isClosed]; intro s hs
  rw [isClosed_iff_exists_zeroLocus] at hs ⊢; rcases hs with ⟨S, rfl⟩
  let φ : MvPolynomial (Fin n × Fin d × Fin d) K →+* MvPolynomial (Fin m × Fin d × Fin d) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun p ↦ P p.1 p.2.1 p.2.2)
  refine ⟨φ '' S, ?_⟩
  ext M
  have hcomp : ∀ f, MvPolynomial.eval (fun p ↦ M p.1 p.2.1 p.2.2) (φ f) =
      MvPolynomial.eval (fun p ↦ Φ M p.1 p.2.1 p.2.2) f := fun f ↦
    RingHom.congr_fun (show (MvPolynomial.eval (fun p ↦ M p.1 p.2.1 p.2.2)).comp φ =
      MvPolynomial.eval (fun p ↦ Φ M p.1 p.2.1 p.2.2) from
      MvPolynomial.ringHom_ext (fun c ↦ by simp [φ]) (fun p ↦ by simp [φ, hΦ M p.1 p.2.1 p.2.2])) f
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hcomp]

/-- Componentwise left multiplication by a fixed matrix tuple is continuous in the affine Zariski
topology. -/
theorem continuous_leftMul {d n : ℕ} {K : Type*} [Field K]
    (A : Fin n → Matrix (Fin d) (Fin d) K) :
    @Continuous _ _ (topology d n K) (topology d n K) (fun M k ↦ A k * M k) :=
  continuous_of_polynomial_coords (fun M k ↦ A k * M k)
    (fun k r c ↦ ∑ j : Fin d, MvPolynomial.C (A k r j) * MvPolynomial.X (k, j, c))
    (fun M k r c ↦ by simp [Matrix.mul_apply])

/-- Componentwise right multiplication by a fixed matrix tuple is continuous in the affine Zariski
topology. -/
theorem continuous_rightMul {d n : ℕ} {K : Type*} [Field K]
    (A : Fin n → Matrix (Fin d) (Fin d) K) :
    @Continuous _ _ (topology d n K) (topology d n K) (fun M k ↦ M k * A k) :=
  continuous_of_polynomial_coords (fun M k ↦ M k * A k)
    (fun k r c ↦ ∑ j : Fin d, MvPolynomial.X (k, r, j) * MvPolynomial.C (A k j c))
    (fun M k r c ↦ by simp [Matrix.mul_apply])

private theorem gl_adjugate_eq_det_smul_inv {d : ℕ} {K : Type*} [Field K] (u : GL (Fin d) K) :
    (u : Matrix (Fin d) (Fin d) K).adjugate =
      (u : Matrix (Fin d) (Fin d) K).det • ((u⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) := by
  have hmul : (u : Matrix (Fin d) (Fin d) K) * ((u⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) =
      1 := by simp
  calc
    (u : Matrix (Fin d) (Fin d) K).adjugate
        = ((u : Matrix (Fin d) (Fin d) K).adjugate * (u : Matrix (Fin d) (Fin d) K)) *
            ((u⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) := by
          rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    _ = (u : Matrix (Fin d) (Fin d) K).det • ((u⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

private theorem gl_det_ne_zero {d : ℕ} {K : Type*} [Field K] (u : GL (Fin d) K) :
    (u : Matrix (Fin d) (Fin d) K).det ≠ 0 := by
  intro h0
  have hmul : (u : Matrix (Fin d) (Fin d) K) * ((u⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) =
      1 := by simp
  exact one_ne_zero (by rw [← Matrix.det_one (n := Fin d) (R := K), ← hmul, Matrix.det_mul, h0,
    zero_mul])

/-- On triples of invertible matrices `g : Fin 3 → GL (Fin d) K`, the rational map
`g ↦ fun i : Fin 2 ↦ ((g 0)⁻¹ * g i.succ : Matrix (Fin d) (Fin d) K)` is continuous from the
induced Zariski subspace topology on `Fin 3 → GL (Fin d) K` to `topology d 2 K`. -/
theorem continuous_inv_mul_pair_gl {d : ℕ} {K : Type*} [Field K] :
    @Continuous (Fin 3 → GL (Fin d) K) (Fin 2 → Matrix (Fin d) (Fin d) K)
      (TopologicalSpace.induced
        (fun g : Fin 3 → GL (Fin d) K ↦ fun k ↦ (g k : Matrix (Fin d) (Fin d) K))
        (topology d 3 K))
      (topology d 2 K)
      (fun g i ↦ (((g 0)⁻¹ * g i.succ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K)) := by
  let coe3 : (Fin 3 → GL (Fin d) K) → (Fin 3 → Matrix (Fin d) (Fin d) K) :=
    fun g k ↦ (g k : Matrix (Fin d) (Fin d) K)
  let Φ : (Fin 3 → GL (Fin d) K) → (Fin 2 → Matrix (Fin d) (Fin d) K) :=
    fun g i ↦ (((g 0)⁻¹ * g i.succ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K)
  let : TopologicalSpace (Fin 3 → Matrix (Fin d) (Fin d) K) := topology d 3 K
  let : TopologicalSpace (Fin 3 → GL (Fin d) K) := TopologicalSpace.induced coe3 (topology d 3 K)
  let : TopologicalSpace (Fin 2 → Matrix (Fin d) (Fin d) K) := topology d 2 K
  let Xmat : Fin 3 → Matrix (Fin d) (Fin d) (MvPolynomial (Fin 3 × Fin d × Fin d) K) :=
    fun k ↦ Matrix.of fun r c ↦ MvPolynomial.X (k, r, c)
  let detPoly : MvPolynomial (Fin 3 × Fin d × Fin d) K := (Xmat 0).det
  let Q : Fin 2 → Fin d → Fin d → MvPolynomial (Fin 3 × Fin d × Fin d) K :=
    fun i r c ↦ ((Xmat 0).adjugate * Xmat i.succ) r c
  let clearDenom : MvPolynomial (Fin 2 × Fin d × Fin d) K →
      MvPolynomial (Fin 3 × Fin d × Fin d) K := fun f ↦
    ∑ m ∈ f.support, MvPolynomial.C (f.coeff m) *
      detPoly ^ (f.totalDegree - m.sum fun _ e ↦ e) *
      ∏ p ∈ m.support, (Q p.1 p.2.1 p.2.2) ^ (m p)
  have heval : ∀ (g : Fin 3 → GL (Fin d) K) (f : MvPolynomial (Fin 2 × Fin d × Fin d) K),
      MvPolynomial.eval (fun p ↦ (coe3 g) p.1 p.2.1 p.2.2) (clearDenom f) =
        ((g 0 : Matrix (Fin d) (Fin d) K).det) ^ f.totalDegree *
          MvPolynomial.eval (fun p ↦ Φ g p.1 p.2.1 p.2.2) f := by
    intro g f
    let ev : MvPolynomial (Fin 3 × Fin d × Fin d) K →+* K :=
      MvPolynomial.eval fun p ↦ (coe3 g) p.1 p.2.1 p.2.2
    have hmapX : ∀ k : Fin 3, ev.mapMatrix (Xmat k) = coe3 g k := fun k ↦ by
      ext r c; simp [ev, Xmat]
    have hdet : ev detPoly = (g 0 : Matrix (Fin d) (Fin d) K).det := by
      simpa [detPoly, hmapX 0, coe3] using RingHom.map_det ev (Xmat 0)
    have hQ : ∀ (i : Fin 2) (r c : Fin d),
        ev (Q i r c) = (g 0 : Matrix (Fin d) (Fin d) K).det * Φ g i r c := by
      intro i r c
      have hmat : ev.mapMatrix ((Xmat 0).adjugate * Xmat i.succ) =
          (g 0 : Matrix (Fin d) (Fin d) K).adjugate * coe3 g i.succ := by
        rw [map_mul, RingHom.map_adjugate, hmapX 0, hmapX i.succ]
      have hentry : ev (Q i r c) =
          ((g 0 : Matrix (Fin d) (Fin d) K).adjugate * coe3 g i.succ) r c :=
        congrFun (congrFun hmat r) c
      rw [hentry, gl_adjugate_eq_det_smul_inv (g 0), Matrix.smul_mul]
      simp [Φ, coe3]
    change ev (clearDenom f) = _
    rw [map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hdeg : m.sum (fun _ e ↦ e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
    have hprod : (∏ p ∈ m.support, ev (Q p.1 p.2.1 p.2.2) ^ m p) =
        ((g 0 : Matrix (Fin d) (Fin d) K).det) ^ (m.sum fun _ e ↦ e) *
          ∏ p, (Φ g p.1 p.2.1 p.2.2) ^ m p := by
      calc
        (∏ p ∈ m.support, ev (Q p.1 p.2.1 p.2.2) ^ m p)
            = (∏ p ∈ m.support, ((g 0 : Matrix (Fin d) (Fin d) K).det) ^ m p) *
                ∏ p ∈ m.support, (Φ g p.1 p.2.1 p.2.2) ^ m p := by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun p _ ↦ by rw [hQ p.1 p.2.1 p.2.2, mul_pow]
        _ = ((g 0 : Matrix (Fin d) (Fin d) K).det) ^ (m.sum fun _ e ↦ e) *
              ∏ p, (Φ g p.1 p.2.1 p.2.2) ^ m p := by
              rw [Finset.prod_pow_eq_pow_sum]; congr 1
              exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
                simp [Finsupp.notMem_support_iff.mp hi]
    rw [map_mul, map_mul, map_pow, map_prod]
    simp only [ev, MvPolynomial.eval_C, map_pow]
    rw [hdet, hprod]
    have hpow :
        ((g 0 : Matrix (Fin d) (Fin d) K).det) ^ (f.totalDegree - m.sum fun _ e ↦ e) *
            ((g 0 : Matrix (Fin d) (Fin d) K).det) ^ (m.sum fun _ e ↦ e) =
          ((g 0 : Matrix (Fin d) (Fin d) K).det) ^ f.totalDegree := by
      rw [← pow_add, Nat.sub_add_cancel hdeg]
    calc
      f.coeff m * ((g 0 : Matrix (Fin d) (Fin d) K).det) ^ (f.totalDegree - m.sum fun _ e ↦ e) *
          (((g 0 : Matrix (Fin d) (Fin d) K).det) ^ (m.sum fun _ e ↦ e) *
            ∏ p, (Φ g p.1 p.2.1 p.2.2) ^ m p)
          = (((g 0 : Matrix (Fin d) (Fin d) K).det) ^ (f.totalDegree - m.sum fun _ e ↦ e) *
              ((g 0 : Matrix (Fin d) (Fin d) K).det) ^ (m.sum fun _ e ↦ e)) *
              (f.coeff m * ∏ p, (Φ g p.1 p.2.1 p.2.2) ^ m p) := by ring
      _ = ((g 0 : Matrix (Fin d) (Fin d) K).det) ^ f.totalDegree *
            (f.coeff m * ∏ p, (Φ g p.1 p.2.1 p.2.2) ^ m p) := by rw [hpow]
  rw [continuous_iff_isClosed]; intro s hs
  rcases isClosed_iff_exists_zeroLocus.mp hs with ⟨S, rfl⟩
  rw [isClosed_induced_iff]
  refine ⟨{M | ∀ h ∈ clearDenom '' S, MvPolynomial.eval (fun p ↦ M p.1 p.2.1 p.2.2) h = 0},
    isClosed_iff_exists_zeroLocus.mpr ⟨clearDenom '' S, rfl⟩, ?_⟩
  ext g
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨fun hg f hf ↦ ?_, fun hg f hf ↦ by rw [heval g f, hg f hf, mul_zero]⟩
  have hzero := hg f hf
  rw [heval g f] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (gl_det_ne_zero (g 0)))

private def extendTuple {d m n : ℕ} {K : Type*} (c : Fin n → Matrix (Fin d) (Fin d) K)
    (N : Fin m → Matrix (Fin d) (Fin d) K) : Fin n → Matrix (Fin d) (Fin d) K :=
  fun k ↦ if hk : k.val < m then N ⟨k.val, hk⟩ else c k

private theorem continuous_extendTuple {d m n : ℕ} {K : Type*} [Field K]
    (c : Fin n → Matrix (Fin d) (Fin d) K) :
    @Continuous _ _ (topology d m K) (topology d n K) (extendTuple c) :=
  continuous_of_polynomial_coords (extendTuple c)
    (fun k r col ↦ if hk : k.val < m then MvPolynomial.X (⟨k.val, hk⟩, r, col)
      else MvPolynomial.C (c k r col))
    (fun N k r col ↦ by by_cases hk : k.val < m <;> simp [extendTuple, hk])

/-- Coordinate projection `M ↦ M ∘ Fin.castLE hmn` on matrix tuples ($m \le n$) is an open map
for the affine Zariski topologies. -/
theorem isOpenMap_castLE {d m n : ℕ} {K : Type*} [Field K] (hmn : m ≤ n) :
    @IsOpenMap _ _ (topology d n K) (topology d m K) (fun M ↦ M ∘ Fin.castLE hmn) := by
  let : TopologicalSpace (Fin n → Matrix (Fin d) (Fin d) K) := topology d n K
  let : TopologicalSpace (Fin m → Matrix (Fin d) (Fin d) K) := topology d m K
  intro U hU
  have himg : (fun M : Fin n → Matrix (Fin d) (Fin d) K ↦ M ∘ Fin.castLE hmn) '' U =
      ⋃ c : Fin n → Matrix (Fin d) (Fin d) K, extendTuple c ⁻¹' U := by
    ext N
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
    refine ⟨fun ⟨M, hM, hMN⟩ ↦ ⟨M, ?_⟩, fun ⟨c, hc⟩ ↦
      ⟨extendTuple c N, hc, by ext i r col; simp [extendTuple, i.isLt]⟩⟩
    subst hMN
    have heq : extendTuple M (M ∘ Fin.castLE hmn) = M := by
      ext k r col; by_cases hk : k.val < m <;> simp [extendTuple, hk, Fin.castLE]
    rwa [heq]
  rw [himg]
  exact isOpen_iUnion fun c ↦ hU.preimage (continuous_extendTuple c)

/-- Every singleton matrix tuple is closed in `topology d n K`. -/
theorem isClosed_singleton {d n : ℕ} {K : Type*} [Field K]
    (M : Fin n → Matrix (Fin d) (Fin d) K) :
    @IsClosed _ (topology d n K) ({M} : Set (Fin n → Matrix (Fin d) (Fin d) K)) := by
  rw [isClosed_iff_exists_zeroLocus]
  refine ⟨Set.range (fun p : Fin n × Fin d × Fin d ↦
      MvPolynomial.X p - MvPolynomial.C (M p.1 p.2.1 p.2.2)), ?_⟩
  ext N
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
  exact ⟨fun h _ ↦ h ▸ rfl, fun h ↦ by ext k r c; exact h (k, r, c)⟩

/-- Over a finite field $K$, the affine Zariski topology on matrix tuples is discrete. -/
theorem discreteTopology_of_finite (d n : ℕ) (K : Type*) [Field K] [Finite K] :
    topology d n K = ⊥ := by
  let : TopologicalSpace (Fin n → Matrix (Fin d) (Fin d) K) := topology d n K
  refine eq_bot_iff.mpr fun s _ ↦ ?_
  rw [← isClosed_compl_iff]
  have hunion : sᶜ = ⋃ M ∈ sᶜ, ({M} : Set (Fin n → Matrix (Fin d) (Fin d) K)) := by ext M; simp
  rw [hunion]
  exact (Set.toFinite sᶜ).isClosed_biUnion fun M _ ↦ isClosed_singleton M

/-- Under standard Lean axioms, non-vacuity witness over $\mathbb{Q}$: the $1 \times 1$
matrix-tuple space is
nontrivial, `evalPoint 1 1 ℚ` distinguishes `0` and `1`, and the principal non-vanishing locus of
$X_{0,0,0}$ is a proper nonempty open set in `topology 1 1 ℚ`. -/
theorem topology_one_one_rat_witness :
    Nontrivial (Fin 1 → Matrix (Fin 1) (Fin 1) ℚ) ∧
      evalPoint 1 1 ℚ 0 ≠ evalPoint 1 1 ℚ 1 ∧
      ∃ U : Set (Fin 1 → Matrix (Fin 1) (Fin 1) ℚ),
        @IsOpen _ (topology 1 1 ℚ) U ∧ U.Nonempty ∧ U ≠ Set.univ := by
  refine ⟨⟨0, 1, fun h ↦ zero_ne_one (congrFun (congrFun (congrFun h 0) 0) 0)⟩, ?_, ?_⟩
  · intro h
    have hmem : MvPolynomial.X ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1)) ∈
        (evalPoint 1 1 ℚ 0).asIdeal := by simp
    rw [h] at hmem
    simp at hmem
  · refine ⟨{M | MvPolynomial.eval (fun p ↦ M p.1 p.2.1 p.2.2)
        (MvPolynomial.X ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1))) ≠ 0},
      isOpen_principal _, ⟨1, by simp⟩, fun h ↦ ?_⟩
    have h0 : (0 : Fin 1 → Matrix (Fin 1) (Fin 1) ℚ) ∈ Set.univ := trivial
    rw [← h] at h0
    exact h0 (by simp)

end TauCeti.MatrixTupleZariski

/-! ### Standard Parabolic Subgroups and Flag Zariski Topology -/

namespace TauCeti.DynkinType

/-- The root-enumeration index of the negative simple root $-\alpha_i$ of a valid Dynkin type. -/
noncomputable def negSimpleIndex (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    Fin t.numRoots :=
  (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i)

/-- Definitional unfolding of `negSimpleIndex`. -/
theorem negSimpleIndex_def (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    t.negSimpleIndex ht i =
      (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
        (t.simpleIndex ht i) := rfl

end TauCeti.DynkinType

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-! #### Standard Parabolic Subgroups -/

section Parabolic

variable (A : Type*) [CommRing A]

/-- The standard parabolic subgroup $P_J(A) \le D.\mathrm{points}(A)$ generated by the Borel
subgroup together with the negative simple root subgroups indexed by $i \in J$. -/
noncomputable def standardParabolic (J : Set (Fin t.rank)) : Subgroup (D.points A) :=
  D.borelSubgroup A ⊔ ⨆ i ∈ J, (D.rootSubgroupPoints (t.negSimpleIndex ht i) A).range

/-- Definitional unfolding of `standardParabolic`. -/
theorem standardParabolic_def (J : Set (Fin t.rank)) :
    D.standardParabolic A J =
      D.borelSubgroup A ⊔ ⨆ i ∈ J, (D.rootSubgroupPoints (t.negSimpleIndex ht i) A).range := rfl

/-- Every standard parabolic subgroup contains the Borel subgroup. -/
theorem borelSubgroup_le_standardParabolic (J : Set (Fin t.rank)) :
    D.borelSubgroup A ≤ D.standardParabolic A J := le_sup_left

/-- The standard parabolic subgroup for the empty set of simple roots is the Borel subgroup. -/
@[simp]
theorem standardParabolic_empty : D.standardParabolic A ∅ = D.borelSubgroup A := by
  simp [standardParabolic_def]

/-- Standard parabolic subgroups are monotone in the indexing set $J$ of simple roots. -/
theorem standardParabolic_mono {I J : Set (Fin t.rank)} (hIJ : I ⊆ J) :
    D.standardParabolic A I ≤ D.standardParabolic A J :=
  sup_le_sup_left (biSup_mono hIJ) _

/-- Every negative simple root subgroup indexed by $i \in J$ lies in $P_J(A)$. -/
theorem rootSubgroupPoints_negSimple_mem_standardParabolic {J : Set (Fin t.rank)}
    {i : Fin t.rank} (hi : i ∈ J) (u : Multiplicative A) :
    D.rootSubgroupPoints (t.negSimpleIndex ht i) A u ∈ D.standardParabolic A J :=
  ((le_biSup (fun j ↦ (D.rootSubgroupPoints (t.negSimpleIndex ht j) A).range) hi).trans
    le_sup_right) ⟨u, rfl⟩

/-- A subgroup contains $P_J(A)$ if and only if it contains the Borel subgroup and every negative
simple root subgroup for $i \in J$. -/
theorem standardParabolic_le_iff {J : Set (Fin t.rank)} {P : Subgroup (D.points A)} :
    D.standardParabolic A J ≤ P ↔
      D.borelSubgroup A ≤ P ∧
        ∀ i ∈ J, ∀ u : Multiplicative A, D.rootSubgroupPoints (t.negSimpleIndex ht i) A u ∈ P := by
  rw [standardParabolic_def, sup_le_iff, iSup₂_le_iff]
  simp only [le_iff_mem_imp_mem, MonoidHom.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

end Parabolic

/-! #### Induced and Coinduced Flag Zariski Topologies -/

section FlagTopology

variable (K : Type*) [Field K]

/-- The induced affine Zariski topology on $n$-tuples of $K$-points of a Chevalley datum. -/
@[instance_reducible]
noncomputable def pointsTupleTopology (n : ℕ) : TopologicalSpace (Fin n → D.points K) :=
  TopologicalSpace.induced
    (fun g : Fin n → D.points K ↦ fun k ↦
      ((g k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K))
    (MatrixTupleZariski.topology D.dim n K)

/-- Definitional unfolding of `pointsTupleTopology`. -/
theorem pointsTupleTopology_def (n : ℕ) :
    D.pointsTupleTopology K n = TopologicalSpace.induced
      (fun g : Fin n → D.points K ↦ fun k ↦
        ((g k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K))
      (MatrixTupleZariski.topology D.dim n K) := rfl

/-- The Zariski quotient topology on the multiple flag space
$\prod_{a \in \mathrm{Fin}\, m} G(K) / P_{J(a)}(K)$, coinduced from `pointsTupleTopology`. -/
@[instance_reducible]
noncomputable def multipleFlagTopology {m : ℕ} (J : Fin m → Set (Fin t.rank)) :
    TopologicalSpace (∀ a : Fin m, D.points K ⧸ D.standardParabolic K (J a)) :=
  TopologicalSpace.coinduced
    (fun g : Fin m → D.points K ↦ fun a : Fin m ↦ (g a : D.points K ⧸ D.standardParabolic K (J a)))
    (D.pointsTupleTopology K m)

/-- Definitional unfolding of `multipleFlagTopology`. -/
theorem multipleFlagTopology_def {m : ℕ} (J : Fin m → Set (Fin t.rank)) :
    D.multipleFlagTopology K J = TopologicalSpace.coinduced
      (fun g : Fin m → D.points K ↦ fun a ↦ (g a : D.points K ⧸ D.standardParabolic K (J a)))
      (D.pointsTupleTopology K m) := rfl

/-- The Zariski quotient topology on $n$-tuples of $J$-flags $(G(K) / P_J(K))^n$. -/
@[instance_reducible]
noncomputable def flagTupleTopology (J : Set (Fin t.rank)) (n : ℕ) :
    TopologicalSpace (Fin n → D.points K ⧸ D.standardParabolic K J) :=
  D.multipleFlagTopology K (fun _ : Fin n ↦ J)

/-- Definitional unfolding of `flagTupleTopology`. -/
theorem flagTupleTopology_def (J : Set (Fin t.rank)) (n : ℕ) :
    D.flagTupleTopology K J n = D.multipleFlagTopology K (fun _ : Fin n ↦ J) := rfl

/-- The Zariski quotient topology on the double flag space
$(G(K) / P_I(K)) \times (G(K) / P_J(K))$, coinduced from `pointsTupleTopology K 2`. -/
@[instance_reducible]
noncomputable def doubleFlagTopology (I J : Set (Fin t.rank)) :
    TopologicalSpace
      ((D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J)) :=
  TopologicalSpace.coinduced
    (fun g : Fin 2 → D.points K ↦
      ((g 0 : D.points K ⧸ D.standardParabolic K I), (g 1 : D.points K ⧸ D.standardParabolic K J)))
    (D.pointsTupleTopology K 2)

/-- Definitional unfolding of `doubleFlagTopology`. -/
theorem doubleFlagTopology_def (I J : Set (Fin t.rank)) :
    D.doubleFlagTopology K I J = TopologicalSpace.coinduced
      (fun g : Fin 2 → D.points K ↦ ((g 0 : D.points K ⧸ D.standardParabolic K I),
        (g 1 : D.points K ⧸ D.standardParabolic K J)))
      (D.pointsTupleTopology K 2) := rfl

/-- A set in the multiple flag space is open in `multipleFlagTopology` if and only if its preimage
in `Fin m → D.points K` is open in `pointsTupleTopology`. -/
theorem isOpen_multipleFlagTopology_iff {m : ℕ} {J : Fin m → Set (Fin t.rank)}
    {U : Set (∀ a : Fin m, D.points K ⧸ D.standardParabolic K (J a))} :
    @IsOpen _ (D.multipleFlagTopology K J) U ↔ @IsOpen _ (D.pointsTupleTopology K m)
      ((fun g : Fin m → D.points K ↦ fun a ↦ (g a : D.points K ⧸ D.standardParabolic K (J a))) ⁻¹'
        U) := Iff.rfl

/-- A set in the $n$-tuple flag space is open in `flagTupleTopology` if and only if its preimage in
`Fin n → D.points K` is open in `pointsTupleTopology`. -/
theorem isOpen_flagTupleTopology_iff {J : Set (Fin t.rank)} {n : ℕ}
    {U : Set (Fin n → D.points K ⧸ D.standardParabolic K J)} :
    @IsOpen _ (D.flagTupleTopology K J n) U ↔ @IsOpen _ (D.pointsTupleTopology K n)
      ((fun g : Fin n → D.points K ↦ fun a ↦ (g a : D.points K ⧸ D.standardParabolic K J)) ⁻¹'
        U) := Iff.rfl

/-- A set in the double flag space is open in `doubleFlagTopology` if and only if its preimage in
`Fin 2 → D.points K` is open in `pointsTupleTopology`. -/
theorem isOpen_doubleFlagTopology_iff {I J : Set (Fin t.rank)}
    {U : Set ((D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J))} :
    @IsOpen _ (D.doubleFlagTopology K I J) U ↔ @IsOpen _ (D.pointsTupleTopology K 2)
      ((fun g : Fin 2 → D.points K ↦ ((g 0 : D.points K ⧸ D.standardParabolic K I),
        (g 1 : D.points K ⧸ D.standardParabolic K J))) ⁻¹' U) := Iff.rfl

/-- Componentwise left multiplication on `Fin n → D.points K` is continuous for
`pointsTupleTopology`. -/
theorem continuous_pointsTuple_leftMul {n : ℕ} (h : Fin n → D.points K) :
    @Continuous _ _ (D.pointsTupleTopology K n) (D.pointsTupleTopology K n)
      (fun g k ↦ h k * g k) := by
  let : TopologicalSpace (Fin n → Matrix (Fin D.dim) (Fin D.dim) K) :=
    MatrixTupleZariski.topology D.dim n K
  let : TopologicalSpace (Fin n → D.points K) := D.pointsTupleTopology K n
  rw [D.pointsTupleTopology_def K n, continuous_induced_rng]
  exact (MatrixTupleZariski.continuous_leftMul
    (fun k ↦ ((h k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K))).comp
    continuous_induced_dom

/-- Componentwise right multiplication on `Fin n → D.points K` is continuous for
`pointsTupleTopology`. -/
theorem continuous_pointsTuple_rightMul {n : ℕ} (h : Fin n → D.points K) :
    @Continuous _ _ (D.pointsTupleTopology K n) (D.pointsTupleTopology K n)
      (fun g k ↦ g k * h k) := by
  let : TopologicalSpace (Fin n → Matrix (Fin D.dim) (Fin D.dim) K) :=
    MatrixTupleZariski.topology D.dim n K
  let : TopologicalSpace (Fin n → D.points K) := D.pointsTupleTopology K n
  rw [D.pointsTupleTopology_def K n, continuous_induced_rng]
  exact (MatrixTupleZariski.continuous_rightMul
    (fun k ↦ ((h k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K))).comp
    continuous_induced_dom

/-- Left diagonal translation on the multiple flag space is continuous in `multipleFlagTopology`. -/
theorem continuous_multipleFlag_leftMul {m : ℕ} (J : Fin m → Set (Fin t.rank)) (g : D.points K) :
    @Continuous _ _ (D.multipleFlagTopology K J) (D.multipleFlagTopology K J)
      (fun (x : ∀ a : Fin m, D.points K ⧸ D.standardParabolic K (J a)) a ↦ g • x a) := by
  let : TopologicalSpace (Fin m → D.points K) := D.pointsTupleTopology K m
  let : TopologicalSpace (∀ a : Fin m, D.points K ⧸ D.standardParabolic K (J a)) :=
    D.multipleFlagTopology K J
  rw [continuous_def]; intro U hU; rw [isOpen_multipleFlagTopology_iff] at hU ⊢
  exact hU.preimage (D.continuous_pointsTuple_leftMul K (fun _ ↦ g))

/-- Left diagonal translation by $g \in D.\mathrm{points}(K)$ is a homeomorphism of the multiple
flag space equipped with `multipleFlagTopology`. -/
noncomputable def multipleFlagLeftMulHomeomorph {m : ℕ} (J : Fin m → Set (Fin t.rank))
    (g : D.points K) :
    @Homeomorph (∀ a : Fin m, D.points K ⧸ D.standardParabolic K (J a))
      (∀ a : Fin m, D.points K ⧸ D.standardParabolic K (J a))
      (D.multipleFlagTopology K J) (D.multipleFlagTopology K J) :=
  @Homeomorph.mk _ _ (D.multipleFlagTopology K J) (D.multipleFlagTopology K J)
    { toFun := fun x a ↦ g • x a
      invFun := fun x a ↦ g⁻¹ • x a
      left_inv := fun x ↦ by ext a; exact inv_smul_smul g (x a)
      right_inv := fun x ↦ by ext a; exact smul_inv_smul g (x a) }
    (D.continuous_multipleFlag_leftMul K J g)
    (D.continuous_multipleFlag_leftMul K J g⁻¹)

/-- Evaluation formula for `multipleFlagLeftMulHomeomorph`. -/
@[simp]
theorem multipleFlagLeftMulHomeomorph_apply {m : ℕ} (J : Fin m → Set (Fin t.rank))
    (g : D.points K) (x : ∀ a : Fin m, D.points K ⧸ D.standardParabolic K (J a)) (a : Fin m) :
    D.multipleFlagLeftMulHomeomorph K J g x a = g • x a := rfl

/-- Evaluation formula for the inverse of `multipleFlagLeftMulHomeomorph`. -/
@[simp]
theorem multipleFlagLeftMulHomeomorph_symm_apply {m : ℕ} (J : Fin m → Set (Fin t.rank))
    (g : D.points K) (x : ∀ a : Fin m, D.points K ⧸ D.standardParabolic K (J a)) (a : Fin m) :
    (@Homeomorph.symm _ _ (D.multipleFlagTopology K J) (D.multipleFlagTopology K J)
      (D.multipleFlagLeftMulHomeomorph K J g)) x a = g⁻¹ • x a := rfl

/-- Left diagonal translation by $g \in D.\mathrm{points}(K)$ is a homeomorphism of the flag-tuple
space equipped with `flagTupleTopology`. -/
noncomputable def flagTupleLeftMulHomeomorph (J : Set (Fin t.rank)) (n : ℕ) (g : D.points K) :
    @Homeomorph (Fin n → D.points K ⧸ D.standardParabolic K J)
      (Fin n → D.points K ⧸ D.standardParabolic K J)
      (D.flagTupleTopology K J n) (D.flagTupleTopology K J n) :=
  D.multipleFlagLeftMulHomeomorph K (fun _ : Fin n ↦ J) g

/-- Evaluation formula for `flagTupleLeftMulHomeomorph`. -/
@[simp]
theorem flagTupleLeftMulHomeomorph_apply (J : Set (Fin t.rank)) (n : ℕ) (g : D.points K)
    (x : Fin n → D.points K ⧸ D.standardParabolic K J) :
    D.flagTupleLeftMulHomeomorph K J n g x = g • x := rfl

/-- Evaluation formula for the inverse of `flagTupleLeftMulHomeomorph`. -/
@[simp]
theorem flagTupleLeftMulHomeomorph_symm_apply (J : Set (Fin t.rank)) (n : ℕ) (g : D.points K)
    (x : Fin n → D.points K ⧸ D.standardParabolic K J) :
    (@Homeomorph.symm _ _ (D.flagTupleTopology K J n) (D.flagTupleTopology K J n)
      (D.flagTupleLeftMulHomeomorph K J n g)) x = g⁻¹ • x := rfl

/-- Left diagonal translation on the double flag space is continuous in `doubleFlagTopology`. -/
theorem continuous_doubleFlag_leftMul (I J : Set (Fin t.rank)) (g : D.points K) :
    @Continuous _ _ (D.doubleFlagTopology K I J) (D.doubleFlagTopology K I J) (fun x ↦ g • x) := by
  let : TopologicalSpace (Fin 2 → D.points K) := D.pointsTupleTopology K 2
  let : TopologicalSpace
      ((D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J)) :=
    D.doubleFlagTopology K I J
  rw [continuous_def]; intro U hU; rw [isOpen_doubleFlagTopology_iff] at hU ⊢
  exact hU.preimage (D.continuous_pointsTuple_leftMul K (fun _ ↦ g))

/-- Left diagonal translation by $g \in D.\mathrm{points}(K)$ is a homeomorphism of the double
flag space equipped with `doubleFlagTopology`. -/
noncomputable def doubleFlagLeftMulHomeomorph (I J : Set (Fin t.rank)) (g : D.points K) :
    @Homeomorph
      ((D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J))
      ((D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J))
      (D.doubleFlagTopology K I J) (D.doubleFlagTopology K I J) :=
  @Homeomorph.mk _ _ (D.doubleFlagTopology K I J) (D.doubleFlagTopology K I J)
    { toFun := fun x ↦ g • x
      invFun := fun x ↦ g⁻¹ • x
      left_inv := fun x ↦ inv_smul_smul g x
      right_inv := fun x ↦ smul_inv_smul g x }
    (D.continuous_doubleFlag_leftMul K I J g)
    (D.continuous_doubleFlag_leftMul K I J g⁻¹)

/-- Evaluation formula for `doubleFlagLeftMulHomeomorph`. -/
@[simp]
theorem doubleFlagLeftMulHomeomorph_apply (I J : Set (Fin t.rank)) (g : D.points K)
    (x : (D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J)) :
    D.doubleFlagLeftMulHomeomorph K I J g x = g • x := rfl

/-- Evaluation formula for the inverse of `doubleFlagLeftMulHomeomorph`. -/
@[simp]
theorem doubleFlagLeftMulHomeomorph_symm_apply (I J : Set (Fin t.rank)) (g : D.points K)
    (x : (D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J)) :
    (@Homeomorph.symm _ _ (D.doubleFlagTopology K I J) (D.doubleFlagTopology K I J)
      (D.doubleFlagLeftMulHomeomorph K I J g)) x = g⁻¹ • x := rfl

/-- The canonical quotient projection from `Fin m → D.points K` to the multiple flag space is an
open map for the Zariski topologies. -/
theorem isOpenMap_multipleFlagQuotient {m : ℕ} (J : Fin m → Set (Fin t.rank)) :
    @IsOpenMap _ _ (D.pointsTupleTopology K m) (D.multipleFlagTopology K J)
      (fun g : Fin m → D.points K ↦ fun a ↦ (g a : D.points K ⧸ D.standardParabolic K (J a))) := by
  let : TopologicalSpace (Fin m → D.points K) := D.pointsTupleTopology K m
  let : TopologicalSpace (∀ a : Fin m, D.points K ⧸ D.standardParabolic K (J a)) :=
    D.multipleFlagTopology K J
  intro U hU; rw [isOpen_multipleFlagTopology_iff]
  have hpre : (fun g : Fin m → D.points K ↦ fun a ↦
      (g a : D.points K ⧸ D.standardParabolic K (J a))) ⁻¹'
      ((fun g : Fin m → D.points K ↦ fun a ↦
        (g a : D.points K ⧸ D.standardParabolic K (J a))) '' U) =
      ⋃ p : ∀ a : Fin m, D.standardParabolic K (J a),
        (fun g : Fin m → D.points K ↦ fun a ↦ g a * (p a : D.points K)) ⁻¹' U := by
    ext g; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    refine ⟨fun ⟨h, hU', heq⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ⟨fun a ↦ g a * (p a : D.points K), hp, ?_⟩⟩
    · refine ⟨fun a ↦ ⟨(g a)⁻¹ * h a, QuotientGroup.eq.mp (congrFun heq a).symm⟩, ?_⟩
      simpa [show (fun a ↦ g a * ((g a)⁻¹ * h a)) = h from
        funext fun a ↦ mul_inv_cancel_left (g a) (h a)] using hU'
    · ext a; exact QuotientGroup.eq.mpr (by simp [(D.standardParabolic K (J a)).inv_mem
        (p a).property])
  rw [hpre]
  exact isOpen_iUnion fun p ↦
    hU.preimage (D.continuous_pointsTuple_rightMul K (fun a ↦ (p a : D.points K)))

/-- For componentwise parabolic inclusions $I(a) \subseteq J(a)$, the induced projection between
multiple flag spaces is an open map. -/
theorem isOpenMap_multipleFlagParabolicQuotient {m : ℕ} {I J : Fin m → Set (Fin t.rank)}
    (hIJ : ∀ a, I a ⊆ J a) :
    @IsOpenMap _ _ (D.multipleFlagTopology K I) (D.multipleFlagTopology K J)
      (fun x a ↦ Subgroup.quotientMapOfLE (D.standardParabolic_mono K (hIJ a)) (x a)) := by
  let : TopologicalSpace (Fin m → D.points K) := D.pointsTupleTopology K m
  let : TopologicalSpace (∀ a : Fin m, D.points K ⧸ D.standardParabolic K (I a)) :=
    D.multipleFlagTopology K I
  let : TopologicalSpace (∀ a : Fin m, D.points K ⧸ D.standardParabolic K (J a)) :=
    D.multipleFlagTopology K J
  intro U hU; rw [isOpen_multipleFlagTopology_iff] at hU
  have himg : (fun x a ↦ Subgroup.quotientMapOfLE (D.standardParabolic_mono K (hIJ a)) (x a)) '' U =
      (fun g : Fin m → D.points K ↦ fun a ↦ (g a : D.points K ⧸ D.standardParabolic K (J a))) ''
        ((fun g : Fin m → D.points K ↦ fun a ↦
          (g a : D.points K ⧸ D.standardParabolic K (I a))) ⁻¹' U) := by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_,
      fun ⟨g, hg, hgy⟩ ↦ ⟨fun a ↦ (g a : D.points K ⧸ D.standardParabolic K (I a)), hg, hgy⟩⟩
    choose g hg using fun a ↦ QuotientGroup.mk_surjective (x a)
    exact ⟨g, by simpa [hg] using hx, (funext fun a ↦ by rw [← hg a]; rfl).trans hxy⟩
  rw [himg]; exact D.isOpenMap_multipleFlagQuotient K J _ hU

/-- For $I \subseteq J$, the parabolic projection $(G(K) / P_I(K))^n \to (G(K) / P_J(K))^n$ is an
open map. -/
theorem isOpenMap_flagTupleParabolicQuotient {I J : Set (Fin t.rank)} (hIJ : I ⊆ J) (n : ℕ) :
    @IsOpenMap _ _ (D.flagTupleTopology K I n) (D.flagTupleTopology K J n)
      (fun x a ↦ Subgroup.quotientMapOfLE (D.standardParabolic_mono K hIJ) (x a)) :=
  D.isOpenMap_multipleFlagParabolicQuotient K (fun _ : Fin n ↦ hIJ)

private def extendPointsTuple {m n : ℕ} (c : Fin n → D.points K) (h : Fin m → D.points K) :
    Fin n → D.points K :=
  fun k ↦ if hk : k.val < m then h ⟨k.val, hk⟩ else c k

private theorem continuous_extendPointsTuple {m n : ℕ} (c : Fin n → D.points K) :
    @Continuous _ _ (D.pointsTupleTopology K m) (D.pointsTupleTopology K n)
      (D.extendPointsTuple K c) := by
  let : TopologicalSpace (Fin m → Matrix (Fin D.dim) (Fin D.dim) K) :=
    MatrixTupleZariski.topology D.dim m K
  let : TopologicalSpace (Fin n → Matrix (Fin D.dim) (Fin D.dim) K) :=
    MatrixTupleZariski.topology D.dim n K
  let : TopologicalSpace (Fin m → D.points K) := D.pointsTupleTopology K m
  let : TopologicalSpace (Fin n → D.points K) := D.pointsTupleTopology K n
  rw [D.pointsTupleTopology_def K n, continuous_induced_rng]
  have hcomp :
      (fun g : Fin n → D.points K ↦ fun k ↦
        ((g k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)) ∘
        D.extendPointsTuple K c =
      (MatrixTupleZariski.extendTuple
        (fun k ↦ ((c k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K))) ∘
        (fun h : Fin m → D.points K ↦ fun k ↦
          ((h k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)) := by
    ext h k r col
    by_cases hk : k.val < m <;> simp [extendPointsTuple, MatrixTupleZariski.extendTuple, hk]
  rw [hcomp]; exact (MatrixTupleZariski.continuous_extendTuple _).comp continuous_induced_dom

/-- Coordinate projection `g ↦ g ∘ Fin.castLE hmn` on point tuples ($m \le n$) is an open map. -/
theorem isOpenMap_pointsTupleCastLE {m n : ℕ} (hmn : m ≤ n) :
    @IsOpenMap _ _ (D.pointsTupleTopology K n) (D.pointsTupleTopology K m)
      (fun g : Fin n → D.points K ↦ g ∘ Fin.castLE hmn) := by
  let : TopologicalSpace (Fin n → D.points K) := D.pointsTupleTopology K n
  let : TopologicalSpace (Fin m → D.points K) := D.pointsTupleTopology K m
  intro U hU
  have himg : (fun g : Fin n → D.points K ↦ g ∘ Fin.castLE hmn) '' U =
      ⋃ c : Fin n → D.points K, D.extendPointsTuple K c ⁻¹' U := by
    ext h; simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
    refine ⟨fun ⟨g, hg, hgh⟩ ↦ ⟨g, ?_⟩, fun ⟨c, hc⟩ ↦
      ⟨D.extendPointsTuple K c h, hc, funext fun i ↦ by simp [extendPointsTuple, i.isLt]⟩⟩
    subst hgh
    have heq : D.extendPointsTuple K g (g ∘ Fin.castLE hmn) = g :=
      funext fun k ↦ by by_cases hk : k.val < m <;> simp [extendPointsTuple, hk, Fin.castLE]
    rwa [heq]
  rw [himg]; exact isOpen_iUnion fun c ↦ hU.preimage (D.continuous_extendPointsTuple K c)

/-- Factor projection `x ↦ x ∘ Fin.castLE hmn` ($m \le n$) is an open map between multiple flag
spaces. -/
theorem isOpenMap_multipleFlagCastLE {m n : ℕ} (hmn : m ≤ n) (J : Fin n → Set (Fin t.rank)) :
    @IsOpenMap _ _ (D.multipleFlagTopology K J)
      (D.multipleFlagTopology K (J ∘ Fin.castLE hmn)) (fun x b ↦ x (Fin.castLE hmn b)) := by
  let : TopologicalSpace (Fin n → D.points K) := D.pointsTupleTopology K n
  let : TopologicalSpace (Fin m → D.points K) := D.pointsTupleTopology K m
  let : TopologicalSpace (∀ a : Fin n, D.points K ⧸ D.standardParabolic K (J a)) :=
    D.multipleFlagTopology K J
  let : TopologicalSpace
      (∀ b : Fin m, D.points K ⧸ D.standardParabolic K ((J ∘ Fin.castLE hmn) b)) :=
    D.multipleFlagTopology K (J ∘ Fin.castLE hmn)
  intro U hU; rw [isOpen_multipleFlagTopology_iff] at hU
  have himg : (fun x : ∀ a : Fin n, D.points K ⧸ D.standardParabolic K (J a) ↦
        fun b : Fin m ↦ x (Fin.castLE hmn b)) '' U =
      (fun h : Fin m → D.points K ↦ fun b : Fin m ↦
        (h b : D.points K ⧸ D.standardParabolic K (J (Fin.castLE hmn b)))) ''
        ((fun g : Fin n → D.points K ↦ g ∘ Fin.castLE hmn) ''
          ((fun g : Fin n → D.points K ↦ fun a ↦
            (g a : D.points K ⧸ D.standardParabolic K (J a))) ⁻¹' U)) := by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      choose g hg using fun a ↦ QuotientGroup.mk_surjective (x a)
      exact ⟨g ∘ Fin.castLE hmn, ⟨g, by simpa [hg] using hx, rfl⟩,
        funext fun b ↦ hg (Fin.castLE hmn b)⟩
    · rintro ⟨h, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨fun a ↦ (g a : D.points K ⧸ D.standardParabolic K (J a)), hg, rfl⟩
  rw [himg]
  exact D.isOpenMap_multipleFlagQuotient K (J ∘ Fin.castLE hmn) _
    (D.isOpenMap_pointsTupleCastLE K hmn _ hU)

/-- Factor projection `x ↦ x ∘ Fin.castLE hmn` ($m \le n$) is an open map on flag tuples. -/
theorem isOpenMap_flagTupleCastLE {m n : ℕ} (hmn : m ≤ n) (J : Set (Fin t.rank)) :
    @IsOpenMap _ _ (D.flagTupleTopology K J n) (D.flagTupleTopology K J m)
      (fun x ↦ x ∘ Fin.castLE hmn) :=
  D.isOpenMap_multipleFlagCastLE K hmn (fun _ : Fin n ↦ J)

end FlagTopology

end TauCeti.DynkinType.ChevalleyDatum
