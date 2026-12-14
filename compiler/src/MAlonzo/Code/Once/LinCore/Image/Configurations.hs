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

module MAlonzo.Code.Once.LinCore.Image.Configurations where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.Image.Configurations._.LTy
d_LTy_78 a0 a1 = ()
-- Once.LinCore.Image.Configurations._.MV
d_MV_774 a0 a1 a2 = ()
-- Once.LinCore.Image.Configurations.fsz
d_fsz_938 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer
d_fsz_938 ~v0 ~v1 = du_fsz_938
du_fsz_938 :: Integer
du_fsz_938 = coe (1 :: Integer)
-- Once.LinCore.Image.Configurations.Sh
d_Sh_940 a0 a1 = ()
data T_Sh_940
  = C__'8739'__950 [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
                   [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
-- Once.LinCore.Image.Configurations.Sh.env
d_env_946 ::
  T_Sh_940 -> [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_env_946 v0
  = case coe v0 of
      C__'8739'__950 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Sh.ops
d_ops_948 ::
  T_Sh_940 -> [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_ops_948 v0
  = case coe v0 of
      C__'8739'__950 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Stk
d_Stk_952 a0 a1 a2 = ()
data T_Stk_952
  = C_'91''93''738'_954 |
    C__'8759''738'__960 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_976
                        T_Stk_952
-- Once.LinCore.Image.Configurations.Slots
d_Slots_962 a0 a1 a2 = ()
data T_Slots_962
  = C_'91''93''7497'_964 |
    C_vw_970 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_976
             T_Slots_962 |
    C_ln_978 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_976
             MAlonzo.Code.Once.LinCore.Core.Values.T_MV_976 T_Slots_962
-- Once.LinCore.Image.Configurations.see
d_see_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Slots_962 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_976
d_see_984 ~v0 ~v1 ~v2 ~v3 v4 = du_see_984 v4
du_see_984 ::
  T_Slots_962 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_976
du_see_984 v0
  = case coe v0 of
      C_vw_970 v3 v4 -> coe v3
      C_ln_978 v4 v5 v6
        -> coe MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_984 v4 v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.tailˢ
d_tail'738'_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Slots_962 -> T_Slots_962
d_tail'738'_996 ~v0 ~v1 ~v2 ~v3 v4 = du_tail'738'_996 v4
du_tail'738'_996 :: T_Slots_962 -> T_Slots_962
du_tail'738'_996 v0
  = case coe v0 of
      C_vw_970 v3 v4 -> coe v4
      C_ln_978 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.seeAt
d_seeAt_1006 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  T_Slots_962 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_976
d_seeAt_1006 ~v0 ~v1 ~v2 v3 v4 v5 = du_seeAt_1006 v3 v4 v5
du_seeAt_1006 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  T_Slots_962 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_976
du_seeAt_1006 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v5
        -> coe du_see_984 (coe v2)
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v5
        -> case coe v0 of
             (:) v6 v7
               -> coe
                    du_seeAt_1006 (coe v7) (coe v5) (coe du_tail'738'_996 (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Cfg
d_Cfg_1016 a0 a1 a2 = ()
data T_Cfg_1016 = C__'8741'__1028 T_Slots_962 T_Stk_952
-- Once.LinCore.Image.Configurations.Cfg.envs
d_envs_1024 :: T_Cfg_1016 -> T_Slots_962
d_envs_1024 v0
  = case coe v0 of
      C__'8741'__1028 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Cfg.opds
d_opds_1026 :: T_Cfg_1016 -> T_Stk_952
d_opds_1026 v0
  = case coe v0 of
      C__'8741'__1028 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.start
d_start_1030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Cfg_1016
d_start_1030 ~v0 ~v1 = du_start_1030
du_start_1030 :: T_Cfg_1016
du_start_1030
  = coe
      C__'8741'__1028
      (coe
         C_vw_970 (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_978)
         (coe C_'91''93''7497'_964))
      (coe
         C__'8759''738'__960
         (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_978)
         (coe C_'91''93''738'_954))
