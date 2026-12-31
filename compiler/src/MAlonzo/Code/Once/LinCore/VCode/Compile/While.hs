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

module MAlonzo.Code.Once.LinCore.VCode.Compile.While where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.TypeEquality
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.WordSig
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.While._.Defs
d_Defs_60 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.While._.LTm
d_LTm_90 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_90 = erased
-- Once.LinCore.VCode.Compile.While._.LTy
d_LTy_92 a0 a1 = ()
-- Once.LinCore.VCode.Compile.While._.Tm
d_Tm_122 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Compile.While._.Sh
d_Sh_794 a0 a1 = ()
-- Once.LinCore.VCode.Compile.While._.Sh.env
d_env_800 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_env_800 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_env_962 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Sh.ops
d_ops_802 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_ops_802 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_ops_964 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Codeᴵ
d_Code'7477'_816 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Compile.While._.Insᴵ
d_Ins'7477'_818 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Compile.While._.Key
d_Key_822 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.While._.Univ
d_Univ_1184 a0 a1 = ()
-- Once.LinCore.VCode.Compile.While._.In.CIn
d_CIn_1398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> ()
d_CIn_1398 = erased
-- Once.LinCore.VCode.Compile.While._.Univ.cts
d_cts_1626 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_1626 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.cts⊆
d_cts'8838'_1628 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_1628 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.keys
d_keys_1630 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_1630 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.lct
d_lct_1632 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_1632 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.nus
d_nus_1634 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_1634 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.obs
d_obs_1636 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_1636 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.ops
d_ops_1638 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_1638 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.tys
d_tys_1640 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_1640 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.tys-cl
d_tys'45'cl_1642 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_1642 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Compile.While.Pre
d_Pre_1644 a0 a1 a2 a3 = ()
data T_Pre_1644
  = C_'91''93'_1648 |
    C__'8759'__1656 MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
                    MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 T_Pre_1644
-- Once.LinCore.VCode.Compile.While.uniqN
d_uniqN_1658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [Integer] -> Bool
d_uniqN_1658 ~v0 ~v1 v2 = du_uniqN_1658 v2
du_uniqN_1658 :: [Integer] -> Bool
du_uniqN_1658 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.Base.d_not_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v1 v2))
             (coe du_uniqN_1658 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.disjN
d_disjN_1664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [Integer] -> [Integer] -> Bool
d_disjN_1664 ~v0 ~v1 v2 v3 = du_disjN_1664 v2 v3
du_disjN_1664 :: [Integer] -> [Integer] -> Bool
du_disjN_1664 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.Base.d_not_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v2 v1))
             (coe du_disjN_1664 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.moved
d_moved_1674 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_moved_1674 ~v0 ~v1 v2 v3 = du_moved_1674 v2 v3
du_moved_1674 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_moved_1674 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v2 ->
         MAlonzo.Code.Data.Bool.Base.d_not_22
           (coe
              eqInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))))
      (coe MAlonzo.Code.Data.List.Base.du_zip_182 v0 v1)
-- Once.LinCore.VCode.Compile.While.movOK
d_movOK_1682 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [Integer] -> [Integer] -> Bool
d_movOK_1682 ~v0 ~v1 v2 v3 = du_movOK_1682 v2 v3
du_movOK_1682 :: [Integer] -> [Integer] -> Bool
du_movOK_1682 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_uniqN_1658
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe (\ v2 -> MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2)))
            (coe du_moved_1674 (coe v0) (coe v1))))
      (coe
         du_disjN_1664
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe (\ v2 -> MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2)))
            (coe du_moved_1674 (coe v0) (coe v1)))
         (coe v1))
-- Once.LinCore.VCode.Compile.While.belowB
d_belowB_1688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> [Integer] -> Bool
d_belowB_1688 ~v0 ~v1 v2 v3 = du_belowB_1688 v2 v3
du_belowB_1688 :: Integer -> [Integer] -> Bool
du_belowB_1688 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe ltInt (coe v2) (coe v0))
             (coe du_belowB_1688 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.nextOK
d_nextOK_1698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> [Integer] -> [Integer] -> Bool
d_nextOK_1698 ~v0 ~v1 v2 v3 v4 = du_nextOK_1698 v2 v3 v4
du_nextOK_1698 :: Integer -> [Integer] -> [Integer] -> Bool
du_nextOK_1698 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_movOK_1682 (coe v1) (coe v2))
      (coe du_belowB_1688 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.While._▹_
d__'9657'__1712 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  T_Pre_1644 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
d__'9657'__1712 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du__'9657'__1712 v5 v6
du__'9657'__1712 ::
  T_Pre_1644 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
du__'9657'__1712 v0 v1
  = case coe v0 of
      C_'91''93'_1648 -> coe v1
      C__'8759'__1656 v3 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702 v3 v5
             (coe du__'9657'__1712 (coe v6) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.lentShape
d_lentShape_1722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Bool
d_lentShape_1722 ~v0 ~v1 v2 v3 = du_lentShape_1722 v2 v3
du_lentShape_1722 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Bool
du_lentShape_1722 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v3 v4
           -> case coe v1 of
                (:) v5 v6
                  -> coe
                       MAlonzo.Code.Once.LinCore.Core.TypeEquality.du_eqT_1156 (coe v3)
                       (coe v5)
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.While.Pops
d_Pops_1730 a0 a1 a2 a3 = ()
data T_Pops_1730 = C_p0_1734 | C_p1_1742 T_Pops_1730
-- Once.LinCore.VCode.Compile.While.popsC
d_popsC_1750 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Pops_1730 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
d_popsC_1750 ~v0 ~v1 v2 ~v3 v4 v5 = du_popsC_1750 v2 v4 v5
du_popsC_1750 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Pops_1730 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
du_popsC_1750 v0 v1 v2
  = case coe v2 of
      C_p0_1734 -> coe MAlonzo.Code.Once.LinCore.Image.Machine.C_end_1694
      C_p1_1742 v7
        -> case coe v0 of
             (:) v8 v9
               -> coe
                    MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702
                    (coe
                       MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                       (coe v9) (coe v1))
                    (coe MAlonzo.Code.Once.LinCore.Image.Machine.C_epop_1436)
                    (coe du_popsC_1750 (coe v9) (coe v1) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.RoundV
d_RoundV_1758 a0 a1 a2 a3 a4 = ()
data T_RoundV_1758
  = C_rnd_1778 [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
               MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
               MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
               [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] T_Pre_1644
               MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
               MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 |
    C_rno_1782
-- Once.LinCore.VCode.Compile.While.consR
d_consR_1794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_RoundV_1758 -> T_RoundV_1758
d_consR_1794 ~v0 ~v1 ~v2 v3 ~v4 v5 ~v6 v7 = du_consR_1794 v3 v5 v7
du_consR_1794 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  T_RoundV_1758 -> T_RoundV_1758
du_consR_1794 v0 v1 v2
  = case coe v2 of
      C_rnd_1778 v3 v4 v5 v6 v7 v8 v9
        -> coe
             C_rnd_1778 (coe v3) (coe v4) (coe v5) (coe v6)
             (coe C__'8759'__1656 v0 v1 v7) (coe v8) (coe v9)
      C_rno_1782 -> coe C_rno_1782
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.roundV
d_roundV_1812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_RoundV_1758
d_roundV_1812 ~v0 ~v1 v2 ~v3 v4 = du_roundV_1812 v2 v4
du_roundV_1812 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_RoundV_1758
du_roundV_1812 v0 v1
  = let v2 = coe C_rno_1782 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702 v4 v6 v7
           -> coe
                du_consR_1794 (coe v4) (coe v6)
                (coe du_roundV_1812 (coe v4) (coe v7))
         MAlonzo.Code.Once.LinCore.Image.Machine.C_case_1714 v8 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v10 v11
                  -> case coe v11 of
                       (:) v12 v13
                         -> case coe v12 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v14 v15
                                -> coe
                                     C_rnd_1778 (coe v10) (coe v14) (coe v15) (coe v13)
                                     (coe C_'91''93'_1648) (coe v8) (coe v9)
                              _ -> coe v2
                       _ -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.While.PopsV
d_PopsV_1830 a0 a1 a2 a3 a4 a5 = ()
data T_PopsV_1830 = C_pv_1840 T_Pops_1730 | C_pvn_1846
-- Once.LinCore.VCode.Compile.While.consP
d_consP_1860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_PopsV_1830 -> T_PopsV_1830
d_consP_1860 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 v9
  = du_consP_1860 v7 v9
du_consP_1860 :: Bool -> T_PopsV_1830 -> T_PopsV_1830
du_consP_1860 v0 v1
  = if coe v0
      then coe C_pvn_1846
      else (case coe v1 of
              C_pv_1840 v3 -> coe C_pv_1840 (coe C_p1_1742 v3)
              C_pvn_1846 -> coe C_pvn_1846
              _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.While.popsV
d_popsV_1878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_1830
d_popsV_1878 ~v0 ~v1 v2 ~v3 ~v4 v5 = du_popsV_1878 v2 v5
du_popsV_1878 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_1830
du_popsV_1878 v0 v1
  = let v2 = coe C_pvn_1846 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_end_1694
           -> coe C_pv_1840 (coe C_p0_1734)
         MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702 v4 v6 v7
           -> case coe v6 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_epop_1436
                  -> case coe v0 of
                       (:) v11 v12
                         -> coe
                              du_consP_1860 (coe du_lentShape_1722 (coe v11) (coe v12))
                              (coe du_popsV_1878 (coe v12) (coe v7))
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.While.FinS
d_FinS_1892 a0 a1 a2 a3 a4 = ()
data T_FinS_1892
  = C_fin'45'l_1906 | C_fin'45'r_1920 | C_fin'45'o_1928
-- Once.LinCore.VCode.Compile.While.finS
d_finS_1936 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  T_FinS_1892
d_finS_1936 ~v0 ~v1 v2 v3 v4 = du_finS_1936 v2 v3 v4
du_finS_1936 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  T_FinS_1892
du_finS_1936 v0 v1 v2
  = let v3 = coe C_fin'45'o_1928 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v4 v5 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v11 v12
                  -> case coe v12 of
                       (:) v13 v14
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v15 v16
                                -> case coe v16 of
                                     (:) v17 v18
                                       -> case coe v10 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
                                              -> case coe v17 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v22 v23
                                                     -> coe C_fin'45'l_1906
                                                   _ -> coe v3
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
                                              -> case coe v17 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v22 v23
                                                     -> coe C_fin'45'r_1920
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> coe v3
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.While.popsOK
d_popsOK_1952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_1830 -> Bool
d_popsOK_1952 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_popsOK_1952 v6
du_popsOK_1952 :: T_PopsV_1830 -> Bool
du_popsOK_1952 v0
  = case coe v0 of
      C_pv_1840 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_pvn_1846 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.ArmV
d_ArmV_1958 a0 a1 a2 a3 a4 = ()
data T_ArmV_1958
  = C_aout_1980 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
                MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
                [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] T_Pre_1644
                T_Pops_1730 |
    C_around_2000 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
                  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
                  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] T_Pre_1644
                  T_Pops_1730 |
    C_ano_2006
-- Once.LinCore.VCode.Compile.While.consA
d_consA_2018 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_ArmV_1958 -> T_ArmV_1958
d_consA_2018 ~v0 ~v1 ~v2 v3 ~v4 v5 ~v6 v7 = du_consA_2018 v3 v5 v7
du_consA_2018 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  T_ArmV_1958 -> T_ArmV_1958
du_consA_2018 v0 v1 v2
  = case coe v2 of
      C_aout_1980 v3 v4 v5 v10 v11
        -> coe C_aout_1980 v3 v4 v5 (coe C__'8759'__1656 v0 v1 v10) v11
      C_around_2000 v3 v4 v5 v10 v11
        -> coe C_around_2000 v3 v4 v5 (coe C__'8759'__1656 v0 v1 v10) v11
      C_ano_2006 -> coe C_ano_2006
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.armV
d_armV_2040 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_ArmV_1958
d_armV_2040 v0 v1 v2 v3 v4
  = let v5 = coe C_ano_2006 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702 v7 v9 v10
           -> coe
                d_armI_2052 (coe v0) (coe v1) (coe v2) (coe v7) (coe v3) (coe v9)
                (coe v10)
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.While.armI
d_armI_2052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_ArmV_1958
d_armI_2052 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_armF_2064 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe du_finS_1936 (coe v2) (coe v3) (coe v5))
-- Once.LinCore.VCode.Compile.While.armF
d_armF_2064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_FinS_1892 -> T_ArmV_1958
d_armF_2064 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_fin'45'l_1906
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
               -> case coe v15 of
                    (:) v16 v17
                      -> case coe v3 of
                           MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v18 v19
                             -> case coe v19 of
                                  (:) v20 v21
                                    -> case coe v20 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v22 v23
                                           -> case coe v5 of
                                                MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v24 v25 v30
                                                  -> coe
                                                       du_outP_2082 (coe v24) (coe v25) (coe v14)
                                                       (coe v16) (coe v23) (coe v17)
                                                       (coe du_popsV_1878 (coe v14) (coe v6))
                                                       (coe
                                                          d_armV_2040 (coe v0) (coe v1)
                                                          (coe
                                                             MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                                                             (coe v14)
                                                             (coe
                                                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                   (coe v16) (coe v23))
                                                                (coe v17)))
                                                          (coe v4) (coe v6))
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fin'45'r_1920
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
               -> case coe v15 of
                    (:) v16 v17
                      -> case coe v3 of
                           MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v18 v19
                             -> case coe v19 of
                                  (:) v20 v21
                                    -> case coe v20 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v22 v23
                                           -> case coe v5 of
                                                MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v24 v25 v30
                                                  -> coe
                                                       du_roundP_2100 (coe v24) (coe v25) (coe v14)
                                                       (coe v22) (coe v16) (coe v17)
                                                       (coe du_popsV_1878 (coe v14) (coe v6))
                                                       (coe
                                                          d_armV_2040 (coe v0) (coe v1)
                                                          (coe
                                                             MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                                                             (coe v14)
                                                             (coe
                                                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                   (coe v22) (coe v16))
                                                                (coe v17)))
                                                          (coe v4) (coe v6))
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fin'45'o_1928
        -> coe
             du_consA_2018 (coe v3) (coe v5)
             (coe d_armV_2040 (coe v0) (coe v1) (coe v3) (coe v4) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.outP
d_outP_2082 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_1830 -> T_ArmV_1958 -> T_ArmV_1958
d_outP_2082 ~v0 ~v1 v2 v3 v4 v5 v6 v7 ~v8 ~v9 v10 v11
  = du_outP_2082 v2 v3 v4 v5 v6 v7 v10 v11
du_outP_2082 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_PopsV_1830 -> T_ArmV_1958 -> T_ArmV_1958
du_outP_2082 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      C_pv_1840 v9 -> coe C_aout_1980 v0 v1 v2 (coe C_'91''93'_1648) v9
      C_pvn_1846
        -> coe
             du_consA_2018
             (coe
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                (coe v2)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v3)
                      (coe v4))
                   (coe v5)))
             (coe
                MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v0 v1
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940))
             (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.roundP
d_roundP_2100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_1830 -> T_ArmV_1958 -> T_ArmV_1958
d_roundP_2100 ~v0 ~v1 v2 v3 v4 v5 v6 v7 ~v8 ~v9 v10 v11
  = du_roundP_2100 v2 v3 v4 v5 v6 v7 v10 v11
du_roundP_2100 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_PopsV_1830 -> T_ArmV_1958 -> T_ArmV_1958
du_roundP_2100 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      C_pv_1840 v9 -> coe C_around_2000 v0 v1 v2 (coe C_'91''93'_1648) v9
      C_pvn_1846
        -> coe
             du_consA_2018
             (coe
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                (coe v2)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v3)
                      (coe v4))
                   (coe v5)))
             (coe
                MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v0 v1
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948))
             (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.armOK
d_armOK_2138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_ArmV_1958 -> Bool
d_armOK_2138 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_armOK_2138 v5
du_armOK_2138 :: T_ArmV_1958 -> Bool
du_armOK_2138 v0
  = case coe v0 of
      C_aout_1980 v1 v2 v3 v8 v9
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_around_2000 v1 v2 v3 v8 v9
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_ano_2006 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.quietP
d_quietP_2146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_quietP_2146 ~v0 ~v1 ~v2 v3 v4 v5 = du_quietP_2146 v3 v4 v5
du_quietP_2146 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
du_quietP_2146 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v6 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v6 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
                  -> case coe v8 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                                -> case coe v13 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                                       -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
                  -> case coe v9 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                                -> case coe v12 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                                       -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v7 v8
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v7 v8
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v8 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
                  -> case coe v9 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
                                -> case coe v12 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                                       -> case coe v13 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                                              -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                            _ -> coe v3
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lconst_1196 v6
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v4
           -> coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.WordSig.du_pureB_28
                (coe
                   MAlonzo.Code.Once.SigOp.Info.du_effect_216
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v4)))
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.While.quietK
d_quietK_2152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_quietK_2152 ~v0 ~v1 v2 v3 = du_quietK_2152 v2 v3
du_quietK_2152 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_quietK_2152 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kcopy_1116
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v4 v5 v6
                  -> case coe v4 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                         -> coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_wordsOnly_1144
                              (coe v7)
                       _ -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kfree_1120
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v4 v5 v6
                  -> coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_wordsOnly_1144
                       (coe v5)
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.While.quietI
d_quietI_2162 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 -> Bool
d_quietI_2162 ~v0 ~v1 v2 v3 v4 = du_quietI_2162 v2 v3 v4
du_quietI_2162 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 -> Bool
du_quietI_2162 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_unpair_1280
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v9 of
                       (:) v10 v11
                         -> case coe v10 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                                -> case coe v1 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
                                       -> case coe v15 of
                                            (:) v16 v17
                                              -> case coe v17 of
                                                   (:) v18 v19
                                                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_pair_1290
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v9 of
                       (:) v10 v11
                         -> case coe v11 of
                              (:) v12 v13
                                -> case coe v1 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
                                       -> case coe v15 of
                                            (:) v16 v17
                                              -> case coe v16 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v18 v19
                                                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_swap_1300
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v9 of
                       (:) v10 v11
                         -> case coe v11 of
                              (:) v12 v13
                                -> case coe v1 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
                                       -> case coe v15 of
                                            (:) v16 v17
                                              -> case coe v17 of
                                                   (:) v18 v19
                                                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_unit_1306
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v6 v7
                  -> case coe v7 of
                       (:) v8 v9 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v4 v5 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v11 v12
                  -> case coe v12 of
                       (:) v13 v14
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v15 v16
                                -> case coe v16 of
                                     (:) v17 v18 -> coe du_quietP_2146 (coe v13) (coe v17) (coe v10)
                                     _ -> coe v3
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_untag_1332
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v9 v10
                  -> case coe v10 of
                       (:) v11 v12
                         -> case coe v11 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                                -> case coe v13 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v15 v16
                                       -> case coe v1 of
                                            MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v17 v18
                                              -> case coe v18 of
                                                   (:) v19 v20
                                                     -> case coe v19 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v21 v22
                                                            -> coe
                                                                 MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                          _ -> coe v3
                                                   _ -> coe v3
                                            _ -> MAlonzo.RTE.mazUnreachableError
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_untag'8321'_1342
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v9 of
                       (:) v10 v11
                         -> case coe v10 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v12 v13
                                -> case coe v1 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
                                       -> case coe v15 of
                                            (:) v16 v17
                                              -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                            _ -> coe v3
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_tag'8321'_1352
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v9 of
                       (:) v10 v11
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v12 v13
                                -> case coe v13 of
                                     (:) v14 v15
                                       -> case coe v14 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v16 v17
                                              -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                            _ -> coe v3
                                     _ -> coe v3
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_elend_1364
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v9 v10
                  -> case coe v9 of
                       (:) v11 v12
                         -> case coe v10 of
                              (:) v13 v14
                                -> case coe v13 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                                       -> case coe v1 of
                                            MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v17 v18
                                              -> case coe v17 of
                                                   (:) v19 v20
                                                     -> case coe v19 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v21 v22
                                                            -> case coe v20 of
                                                                 (:) v23 v24
                                                                   -> case coe v18 of
                                                                        (:) v25 v26
                                                                          -> coe
                                                                               MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                                        _ -> coe v3
                                                                 _ -> coe v3
                                                          _ -> coe v3
                                                   _ -> coe v3
                                            _ -> MAlonzo.RTE.mazUnreachableError
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_eunlend_1376
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v9 v10
                  -> case coe v9 of
                       (:) v11 v12
                         -> case coe v11 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                                -> case coe v12 of
                                     (:) v15 v16
                                       -> case coe v10 of
                                            (:) v17 v18
                                              -> case coe v1 of
                                                   MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v19 v20
                                                     -> case coe v19 of
                                                          (:) v21 v22
                                                            -> case coe v20 of
                                                                 (:) v23 v24
                                                                   -> case coe v23 of
                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v25 v26
                                                                          -> coe
                                                                               MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                                        _ -> coe v3
                                                                 _ -> coe v3
                                                          _ -> coe v3
                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                            _ -> coe v3
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_elift_1382
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v6 v7
                  -> case coe v6 of
                       (:) v8 v9 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_efst_1392
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v8 of
                       (:) v10 v11
                         -> case coe v10 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                                -> case coe v1 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
                                       -> case coe v14 of
                                            (:) v16 v17
                                              -> case coe v17 of
                                                   (:) v18 v19
                                                     -> case coe v18 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v20 v21
                                                            -> coe
                                                                 MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                          _ -> coe v3
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_esnd_1402
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v8 of
                       (:) v10 v11
                         -> case coe v10 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                                -> case coe v1 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
                                       -> case coe v14 of
                                            (:) v16 v17
                                              -> case coe v17 of
                                                   (:) v18 v19
                                                     -> case coe v18 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v20 v21
                                                            -> coe
                                                                 MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                          _ -> coe v3
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_eapp_1428
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v8 of
                       (:) v10 v11
                         -> case coe v10 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v12 v13
                                -> case coe v1 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
                                       -> case coe v14 of
                                            (:) v16 v17
                                              -> case coe v17 of
                                                   (:) v18 v19
                                                     -> case coe v18 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v20 v21
                                                            -> coe
                                                                 MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                          _ -> coe v3
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_epop_1436
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v7 v8
                  -> case coe v7 of
                       (:) v9 v10 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_eword_1444
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v7 v8
                  -> case coe v7 of
                       (:) v9 v10
                         -> case coe v9 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v11
                                -> case coe v8 of
                                     (:) v12 v13
                                       -> case coe v1 of
                                            MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
                                              -> case coe v14 of
                                                   (:) v16 v17
                                                     -> case coe v16 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v18
                                                            -> case coe v15 of
                                                                 (:) v19 v20
                                                                   -> coe
                                                                        MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                                 _ -> coe v3
                                                          _ -> coe v3
                                                   _ -> coe v3
                                            _ -> MAlonzo.RTE.mazUnreachableError
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_epair_1456 v5 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v11 v12
                  -> case coe v11 of
                       (:) v13 v14
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v15 v16
                                -> case coe v15 of
                                     (:) v17 v18
                                       -> case coe v17 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                                              -> case coe v18 of
                                                   (:) v21 v22
                                                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> coe v3
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_call_1464 v4 v5 v7
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v9 of
                       (:) v10 v11
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v12 v13
                                -> case coe v13 of
                                     (:) v14 v15 -> coe du_quietK_2152 (coe v4) (coe v7)
                                     _ -> coe v3
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.While.quietPre
d_quietPre_2172 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  T_Pre_1644 -> Bool
d_quietPre_2172 ~v0 ~v1 v2 ~v3 v4 = du_quietPre_2172 v2 v4
du_quietPre_2172 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  T_Pre_1644 -> Bool
du_quietPre_2172 v0 v1
  = case coe v1 of
      C_'91''93'_1648 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C__'8759'__1656 v3 v5 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_quietI_2162 (coe v0) (coe v3) (coe v5))
             (coe du_quietPre_2172 (coe v3) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.roundOK
d_roundOK_2184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_RoundV_1758 -> Bool
d_roundOK_2184 v0 v1 v2 v3 ~v4 v5 = du_roundOK_2184 v0 v1 v2 v3 v5
du_roundOK_2184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  T_RoundV_1758 -> Bool
du_roundOK_2184 v0 v1 v2 v3 v4
  = case coe v4 of
      C_rnd_1778 v5 v6 v7 v8 v9 v10 v11
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_quietPre_2172 (coe v2) (coe v9))
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   du_armOK_2138
                   (coe
                      d_armV_2040 (coe v0) (coe v1)
                      (coe
                         MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                         (coe v5)
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v6) (coe v8)))
                      (coe v3) (coe v10)))
                (coe
                   du_armOK_2138
                   (coe
                      d_armV_2040 (coe v0) (coe v1)
                      (coe
                         MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                         (coe v5)
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v7) (coe v8)))
                      (coe v3) (coe v11))))
      C_rno_1782 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.Cov._.CIn
d_CIn_2216 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> ()
d_CIn_2216 = erased
-- Once.LinCore.VCode.Compile.While.Cov.cinPre
d_cinPre_2376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  T_Pre_1644 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cinPre_2376 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8
  = du_cinPre_2376 v6 v8
du_cinPre_2376 ::
  T_Pre_1644 -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cinPre_2376 v0 v1
  = case coe v0 of
      C_'91''93'_1648
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v1)
      C__'8759'__1656 v3 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe du_cinPre_2376 (coe v6) (coe v8))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe du_cinPre_2376 (coe v6) (coe v8)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.Cov.cinPops
d_cinPops_2398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Pops_1730 -> AgdaAny
d_cinPops_2398 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 = du_cinPops_2398 v3 v6
du_cinPops_2398 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Pops_1730 -> AgdaAny
du_cinPops_2398 v0 v1
  = case coe v1 of
      C_p0_1734 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_p1_1742 v6
        -> case coe v0 of
             (:) v7 v8
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe du_cinPops_2398 (coe v8) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.Cov.cinArm
d_cinArm_2416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  T_Pre_1644 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  AgdaAny -> AgdaAny -> AgdaAny
d_cinArm_2416 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 v10 v11
  = du_cinArm_2416 v7 v10 v11
du_cinArm_2416 :: T_Pre_1644 -> AgdaAny -> AgdaAny -> AgdaAny
du_cinArm_2416 v0 v1 v2
  = case coe v0 of
      C_'91''93'_1648 -> coe v2
      C__'8759'__1656 v4 v6 v7
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v8)
                    (coe du_cinArm_2416 (coe v7) (coe v9) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
