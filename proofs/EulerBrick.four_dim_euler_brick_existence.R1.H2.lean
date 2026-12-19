import OMAReductions.R_EulerBrick_four_dim_euler_brick_existence_R1
import FormalConjectures.Wikipedia.EulerBrick

open EulerBrick

-- Credit: @jeonbik

theorem OMA.solution : OMA.R_EulerBrick_four_dim_euler_brick_existence_R1.H2 :=
  fun h => h 4 (by omega)
