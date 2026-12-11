{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.VCode.Compile.FrameSize where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.DivMod
import qualified MAlonzo.Code.Data.Nat.Properties

-- Once.LinCore.VCode.Compile.FrameSize.up
d_up_10 :: Integer -> Integer -> Integer
d_up_10 v0 v1
  = coe
      mulInt
      (coe
         MAlonzo.Code.Data.Nat.Base.du__'47'__318
         (coe addInt (coe v0) (coe v1))
         (coe addInt (coe (1 :: Integer)) (coe v0)))
      (coe addInt (coe (1 :: Integer)) (coe v0))
-- Once.LinCore.VCode.Compile.FrameSize.up-≥
d_up'45''8805'_20 ::
  Integer -> Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_up'45''8805'_20 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'43''45'cancel'737''45''8804'_3556
      (coe v0)
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
         (coe
            MAlonzo.Code.Data.Nat.Properties.du_'8804''45'reflexive_2896
            (coe addInt (coe v0) (coe v1)))
         (coe
            MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'737''45''8804'_3682
            (d_up_10 (coe v0) (coe v1))
            (remInt
               (coe addInt (coe v0) (coe v1))
               (coe addInt (coe (1 :: Integer)) (coe v0)))
            v0
            (coe
               MAlonzo.Code.Data.Nat.Base.du_s'8804's'8315''185'_62
               (coe
                  MAlonzo.Code.Data.Nat.DivMod.du_m'37'n'60'n_166
                  (coe addInt (coe v0) (coe v1))
                  (coe addInt (coe (1 :: Integer)) (coe v0))))))
-- Once.LinCore.VCode.Compile.FrameSize.round
d_round_32 :: Integer -> Integer -> Integer -> Integer
d_round_32 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
      (d_up_10 (coe v0) (coe addInt (coe v1) (coe v2))) v1
-- Once.LinCore.VCode.Compile.FrameSize.round-≥
d_round'45''8805'_46 ::
  Integer ->
  Integer -> Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_round'45''8805'_46 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'43''45'cancel'737''45''8804'_3556
      (coe v1)
      (coe d_up'45''8805'_20 (coe v0) (coe addInt (coe v1) (coe v2)))
-- Once.LinCore.VCode.Compile.FrameSize.round-aligned
d_round'45'aligned_64 ::
  Integer ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_round'45'aligned_64 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Data.Nat.Base.du__'47'__318
         (coe addInt (coe addInt (coe v0) (coe v1)) (coe v2))
         (coe addInt (coe (1 :: Integer)) (coe v0)))
      erased
