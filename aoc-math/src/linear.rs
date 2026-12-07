use std::ops::{Neg, SubAssign};

use aoc_collections::matrix::Matrix;
use num::{One, Signed, Zero};

#[derive(Debug, thiserror::Error)]
pub enum LinearError {
    #[error("Solution is not unique")]
    NonUniqueSolution,
}

pub fn gaussian_elimination<T>(matrix: &mut Matrix<T>) -> Result<Vec<T>, LinearError>
where
    T: Copy + PartialOrd + Zero + One + Signed + SubAssign,
{
    let n = matrix.num_rows();
    for k in 0..n {
        let max_v = pivot(matrix, k);
        if max_v.is_zero() {
            return Err(LinearError::NonUniqueSolution);
        }

        for i in k + 1..n {
            if matrix[i][k] == T::zero() {
                continue;
            }
            let fac = matrix[i][k] / matrix[k][k];
            for j in k..n + 1 {
                let r = fac * matrix[k][j];
                matrix[i][j] -= r;
            }
        }
    }

    // backprop
    for k in (0..n).rev() {
        matrix[k][n] = matrix[k][n] / matrix[k][k];
        matrix[k][k] = T::one();
        for i in 0..k {
            matrix[i][n] = matrix[i][n] - matrix[i][k] * matrix[k][n];
            matrix[i][k] = T::zero();
        }
    }

    Ok((0..n).map(|k| matrix[k][n]).collect())
}

pub fn pivot<T>(matrix: &mut Matrix<T>, pivot_row: usize) -> T
where
    T: PartialOrd + Zero + Neg<Output = T> + Copy,
{
    let mut max_row = pivot_row;
    // annoying, but this will allow us to work with other types that
    // sort-of act like numbers
    let mut max_v = matrix[pivot_row][pivot_row];
    if max_v < T::zero() {
        max_v = -max_v;
    }
    for row in pivot_row + 1..matrix.num_rows() {
        let mut v = matrix[row][pivot_row];
        if v < T::zero() {
            v = -v;
        }
        if v > max_v {
            max_row = row;
            max_v = v;
        }
    }

    if max_row != pivot_row {
        matrix.swap_rows(max_row, pivot_row);
    }

    max_v
}

#[cfg(test)]
mod tests {
    use fraction::Fraction;

    use super::*;

    #[test]
    fn test_pivot() {
        let mut m: Matrix<Fraction> = Matrix::new(10, 11);
        m[1][1] = 101.into();
        m[5][0] = 11.into();
        m[7][0] = 2.into();
        m[9][0] = (-55).into();

        let mut expected: Matrix<Fraction> = Matrix::new(10, 11);
        expected[0][0] = (-55).into();
        expected[1][1] = 101.into();
        expected[5][0] = 11.into();
        expected[7][0] = 2.into();

        assert_eq!(pivot(&mut m, 0), 55.into());

        assert_eq!(m, expected);
    }

    #[test]
    fn test_gaussian() {
        let mut m: Matrix<Fraction> = Matrix::new_from_vec(
            3,
            4,
            [2, 1, -1, 8, -3, -1, 2, -11, -2, 1, 2, -3]
                .into_iter()
                .map(Fraction::from)
                .collect(),
        )
        .unwrap();

        let expected: Matrix<Fraction> = Matrix::new_from_vec(
            3,
            4,
            [1, 0, 0, 2, 0, 1, 0, 3, 0, 0, 1, -1]
                .into_iter()
                .map(Fraction::from)
                .collect(),
        )
        .unwrap();

        let res = gaussian_elimination(&mut m).unwrap();

        assert_eq!(m, expected);
        assert_eq!(res, vec![2.into(), 3.into(), (-1).into()]);
    }
}
