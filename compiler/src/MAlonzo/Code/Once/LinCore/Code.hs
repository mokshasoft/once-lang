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

module MAlonzo.Code.Once.LinCore.Code where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.Flat
import qualified MAlonzo.Code.Once.LinCore.Values
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.Code._.LTy
d_LTy_74 a0 a1 = ()
-- Once.LinCore.Code._.MV
d_MV_754 a0 a1 a2 = ()
-- Once.LinCore.Code.fsz
d_fsz_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 -> Integer) -> Integer
d_fsz_918 ~v0 ~v1 = du_fsz_918
du_fsz_918 :: Integer
du_fsz_918 = coe (1 :: Integer)
-- Once.LinCore.Code.Sh
d_Sh_920 a0 a1 = ()
data T_Sh_920
  = C__'8739'__930 [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
                   [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
-- Once.LinCore.Code.Sh.env
d_env_926 :: T_Sh_920 -> [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
d_env_926 v0
  = case coe v0 of
      C__'8739'__930 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Sh.ops
d_ops_928 :: T_Sh_920 -> [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
d_ops_928 v0
  = case coe v0 of
      C__'8739'__930 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Stk
d_Stk_932 a0 a1 a2 = ()
data T_Stk_932
  = C_'91''93''738'_934 |
    C__'8759''738'__940 MAlonzo.Code.Once.LinCore.Values.T_MV_956
                        T_Stk_932
-- Once.LinCore.Code.Slots
d_Slots_942 a0 a1 a2 = ()
data T_Slots_942
  = C_'91''93''7497'_944 |
    C_vw_950 MAlonzo.Code.Once.LinCore.Values.T_MV_956 T_Slots_942 |
    C_ln_958 MAlonzo.Code.Once.LinCore.Values.T_MV_956
             MAlonzo.Code.Once.LinCore.Values.T_MV_956 T_Slots_942
-- Once.LinCore.Code.see
d_see_964 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  [MAlonzo.Code.Once.LinCore.Core.T_LTy_178] ->
  T_Slots_942 -> MAlonzo.Code.Once.LinCore.Values.T_MV_956
d_see_964 ~v0 ~v1 ~v2 ~v3 v4 = du_see_964 v4
du_see_964 ::
  T_Slots_942 -> MAlonzo.Code.Once.LinCore.Values.T_MV_956
du_see_964 v0
  = case coe v0 of
      C_vw_950 v3 v4 -> coe v3
      C_ln_958 v4 v5 v6
        -> coe MAlonzo.Code.Once.LinCore.Values.C_mpair_964 v4 v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Cfg
d_Cfg_974 a0 a1 a2 = ()
data T_Cfg_974 = C__'8741'__986 T_Slots_942 T_Stk_932
-- Once.LinCore.Code.Cfg.envs
d_envs_982 :: T_Cfg_974 -> T_Slots_942
d_envs_982 v0
  = case coe v0 of
      C__'8741'__986 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Cfg.opds
d_opds_984 :: T_Cfg_974 -> T_Stk_932
d_opds_984 v0
  = case coe v0 of
      C__'8741'__986 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.start
d_start_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 -> Integer) -> T_Cfg_974
d_start_988 ~v0 ~v1 = du_start_988
du_start_988 :: T_Cfg_974
du_start_988
  = coe
      C__'8741'__986
      (coe
         C_vw_950 (coe MAlonzo.Code.Once.LinCore.Values.C_mone_958)
         (coe C_'91''93''7497'_944))
      (coe
         C__'8759''738'__940
         (coe MAlonzo.Code.Once.LinCore.Values.C_mone_958)
         (coe C_'91''93''738'_934))
