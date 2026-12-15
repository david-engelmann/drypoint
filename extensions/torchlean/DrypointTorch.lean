-- extensions/torchlean/DrypointTorch.lean
-- Optional TorchLean runtime bridge separated from pure-Lean `Drypoint.TorchSSA`.

import Drypoint.TorchSSA
import TorchLean

namespace Drypoint.Extensions.Torch

/-- Re-export pure SSA graph lowering under the TorchLean extension namespace. -/
abbrev lowerGraphToLipschitzChain := Drypoint.TorchSSA.lowerToLipschitzChain

end Drypoint.Extensions.Torch
