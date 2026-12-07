use std::{
    fmt::Display,
    ops::{Index, IndexMut},
};

/// A dynamic matrix type that can be thought of as a more specialized grid.
#[derive(Debug, Clone, PartialEq)]
pub struct Matrix<T> {
    pub vals: Vec<T>,
    cols: usize,
}

impl<T> Matrix<T> {
    pub fn num_rows(&self) -> usize {
        self.vals.len() / self.cols
    }

    pub const fn num_cols(&self) -> usize {
        self.cols
    }

    pub fn swap_rows(&mut self, row_one: usize, row_two: usize) {
        if row_one == row_two {
            return;
        }

        let cols = self.cols;
        for col in 0..cols {
            self.vals.swap(row_one * cols + col, row_two * cols + col);
        }
    }

    pub fn add_row<Iter: IntoIterator<Item = T>>(&mut self, vals: Iter) {
        self.vals.extend(vals);
    }
}

#[derive(Debug, thiserror::Error)]
pub enum MatrixError {
    #[error("Vec len does not match expected number of elements")]
    WrongSpec,
}

impl<T> Matrix<T>
where
    T: Default + Clone,
{
    pub fn new(rows: usize, cols: usize) -> Self {
        Self {
            vals: vec![T::default(); rows * cols],
            cols,
        }
    }

    pub fn new_from_vec(rows: usize, cols: usize, vals: Vec<T>) -> Result<Self, MatrixError> {
        if vals.len() != rows * cols {
            Err(MatrixError::WrongSpec)
        } else {
            Ok(Self { vals, cols })
        }
    }
}

impl<T> Index<usize> for Matrix<T> {
    type Output = [T];

    fn index(&self, row: usize) -> &Self::Output {
        let r = row * self.cols;
        &self.vals[r..(r + self.cols)]
    }
}

impl<T> IndexMut<usize> for Matrix<T> {
    fn index_mut(&mut self, row: usize) -> &mut Self::Output {
        let r = row * self.cols;
        &mut self.vals[r..(r + self.cols)]
    }
}

impl<T: Display> Display for Matrix<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for row in 0..self.num_rows() {
            let out = self[row].iter().map(|v| v.to_string()).collect::<Vec<_>>();
            writeln!(f, "{}", out.join(", "))?;
        }
        Ok(())
    }
}
