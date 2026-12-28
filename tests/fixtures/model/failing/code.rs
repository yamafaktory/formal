use std::collections::{
    BTreeMap,
    BTreeSet,
};

#[derive(Debug, Clone, PartialEq)]
pub struct Coin {
    pub worth: u8,
}

pub fn minted(n: &u8) -> Result<Coin, String> {
    if *n == 0 {
        Err(String::from("zero"))
    } else {
        Ok(Coin { worth: 200 + n })
    }
}

pub fn minted_all(items: &[u8]) -> Result<Vec<Coin>, String> {
    items.iter().map(minted).collect()
}

pub fn worth_of(items: &[u8]) -> Result<usize, String> {
    let coins = items
        .iter()
        .filter(|item| **item != 3)
        .map(|item| minted(item))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(coins.iter().map(|coin| usize::from(coin.worth)).sum())
}

pub fn until_zero(items: &[u8]) -> (Option<Vec<u8>>, u8) {
    let mut met = 0u8;
    let held: Option<Vec<u8>> = items
        .iter()
        .map(|item| {
            met += 1;
            if *item == 0 { None } else { Some(*item) }
        })
        .collect();
    (held, met)
}

pub fn turned_small(items: &[u8]) -> Result<Vec<u8>, u8> {
    items
        .iter()
        .map(|item| if *item < 3 { Ok(*item) } else { Err(*item) })
        .rev()
        .collect()
}

pub fn half_set(items: &[u8]) -> Option<BTreeSet<u8>> {
    items
        .iter()
        .map(|item| if *item == 255 { None } else { Some(*item / 2) })
        .collect()
}

pub fn whole_word(items: &[Option<char>]) -> Option<String> {
    items.iter().copied().collect()
}

pub fn checked_all(items: &[u8]) -> Result<(), u8> {
    items
        .iter()
        .map(|item| if *item > 2 { Err(*item) } else { Ok(()) })
        .collect()
}

pub fn worth_by(items: &[u8]) -> Result<BTreeMap<u8, u8>, String> {
    return items
        .iter()
        .map(|item| minted(item).map(|coin| (*item, coin.worth)))
        .collect();
}
