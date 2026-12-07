import Lake
open Lake DSL

package «convex-body-affine-volume-geometry» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «ConvexBodyAffineGeometry» where
  roots := #[`ConvexBodyAffineGeometry]
