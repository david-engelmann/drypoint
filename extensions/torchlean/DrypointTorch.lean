-- extensions/torchlean/DrypointTorch.lean
-- Optional TorchLean tensor verification bridge separated from pure-Lean `Drypoint.TorchSSA`.

import Drypoint.TorchSSA
import TorchLean.Verify.Tensor

namespace Drypoint.Extensions.Torch

/-- Re-export pure SSA graph lowering under the TorchLean extension namespace. -/
abbrev lowerGraphToLipschitzChain := Drypoint.TorchSSA.lowerToLipschitzChain

/-- Re-export TorchLean CROWN ordered-box predicate alongside SSA Lipschitz composition. -/
abbrev crownBoxOrdered := @TorchLean.CROWN.Box.isOrdered

end Drypoint.Extensions.Torch
