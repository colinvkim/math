"""Check the exponent inequalities in §§3–6 using exact arithmetic."""

from fractions import Fraction as F


def require(condition, step):
    if not condition:
        raise ArithmeticError(step)


def main():
    rho = F("0.3334")
    b = tuple(map(F, ("0.0579", "0.173", "0.345", "0.505")))
    beta, gamma, overlap = map(F, ("0.942", "0.64", "0.86"))
    require(rho > F(1, 3), "single restriction")
    require(beta < 1 - b[0], "initial maximum degree")
    loss = F(0)
    for j in range(1, len(b)):
        require(1 - loss > (1 + rho) * b[j], f"pool {j + 1} capacity")
        loss += rho * b[j]
        require(loss < b[j - 1], f"pool {j + 1} occupancy")
    require(2 * b[-1] > 1, "first blue vertices")
    require(1 + gamma - beta < 3 * beta / 4, "unsaturated vertices")
    require(0 < gamma < overlap < 2 * beta - 1 < 1, "neighborhood packing")
    for j in range(1, 4):
        exponent = j - beta - overlap - gamma * (j - 1)
        require(exponent < 0, f"failure probability for {j} earlier neighbors")
        print(f"{j} earlier: N^({exponent})")


if __name__ == "__main__":
    main()
