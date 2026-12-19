import OMAReductions.R_SternPrime_stern_primes_finite_R1

open SternPrime

-- Credit: @jeonbik

theorem OMA.solution : OMA.R_SternPrime_stern_primes_finite_R1.H2 := by
  intro h
  refine Set.Finite.subset (Set.toFinite _) ?_
  intro q hq
  exact (h q).mp hq
