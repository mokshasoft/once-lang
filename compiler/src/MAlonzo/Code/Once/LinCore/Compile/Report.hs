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

module MAlonzo.Code.Once.LinCore.Compile.Report where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Data.String.Properties
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.Compile.Report._.Key
d_Key_18 a0 a1 a2 = ()
-- Once.LinCore.Compile.Report._.AKey
d_AKey_60 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_AKey_60 = erased
-- Once.LinCore.Compile.Report._.Univ
d_Univ_62 a0 a1 = ()
-- Once.LinCore.Compile.Report._.allK
d_allK_66 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_allK_66 ~v0 ~v1 = du_allK_66
du_allK_66 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_allK_66
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_2948
-- Once.LinCore.Compile.Report._.Univ.cts
d_cts_70 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_70 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_2660 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.cts⊆
d_cts'8838'_72 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_72 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_2664 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.keys
d_keys_74 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_74 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_2650 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.lct
d_lct_76 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_76 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_2670 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.nus
d_nus_78 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_78 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_2654 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.obs
d_obs_80 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_80 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_2656 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.ops
d_ops_82 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_82 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_2658 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.tys
d_tys_84 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_84 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_2652 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.tys-cl
d_tys'45'cl_86 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_86 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_2668 (coe v0)
-- Once.LinCore.Compile.Report._.Verdict
d_Verdict_94 a0 a1 = ()
-- Once.LinCore.Compile.Report.Own
d_Own_104 a0 a1 = ()
data T_Own_104 = C_owned_106 | C_borrowed_108
-- Once.LinCore.Compile.Report.Line
d_Line_110 a0 a1 = ()
data T_Line_110
  = C_line_124 MAlonzo.Code.Once.SourcePath.T_SrcPath_60 T_Own_104
               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_828
-- Once.LinCore.Compile.Report.Line.path
d_path_118 ::
  T_Line_110 -> MAlonzo.Code.Once.SourcePath.T_SrcPath_60
d_path_118 v0
  = case coe v0 of
      C_line_124 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.Line.own
d_own_120 :: T_Line_110 -> T_Own_104
d_own_120 v0
  = case coe v0 of
      C_line_124 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.Line.verdict
d_verdict_122 ::
  T_Line_110 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_828
d_verdict_122 v0
  = case coe v0 of
      C_line_124 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.placeOf
d_placeOf_128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_996 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1020 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_placeOf_128 ~v0 ~v1 v2 v3 = du_placeOf_128 v2 v3
du_placeOf_128 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_996 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1020 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_placeOf_128 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1060 v3 v4 v5 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1010 v10 v11 v12
                  -> case coe v10 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v13
                         -> case coe v11 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v14
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                                        (coe C_owned_106))
                              _ -> coe v2
                       _ -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1072 v3 v4 v5 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1010 v11 v12 v13
                  -> case coe v11 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v14
                         -> case coe v14 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                                -> case coe v15 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v17
                                       -> coe
                                            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                                               (coe C_borrowed_108))
                                     _ -> coe v2
                              _ -> coe v2
                       _ -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v2)
-- Once.LinCore.Compile.Report.lineOf
d_lineOf_134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_828 ->
  Maybe T_Line_110
d_lineOf_134 ~v0 ~v1 v2 v3 = du_lineOf_134 v2 v3
du_lineOf_134 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_828 ->
  Maybe T_Line_110
du_lineOf_134 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
           -> case coe v3 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
                  -> case coe v1 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe C_line_124 (coe v4) (coe v5) (coe v6))
                       _ -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v2)
-- Once.LinCore.Compile.Report.foldLine
d_foldLine_142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Line_110
d_foldLine_142 v0 ~v1 v2 = du_foldLine_142 v0 v2
du_foldLine_142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Line_110
du_foldLine_142 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             du_lineOf_134 (coe du_placeOf_128 (coe v2) (coe v3))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_verdictOf_2216
                (coe v0) (coe v2) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.consM
d_consM_146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe T_Line_110 -> [T_Line_110] -> [T_Line_110]
d_consM_146 ~v0 ~v1 v2 v3 = du_consM_146 v2 v3
du_consM_146 :: Maybe T_Line_110 -> [T_Line_110] -> [T_Line_110]
du_consM_146 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.linesOf
d_linesOf_154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [T_Line_110]
d_linesOf_154 v0 ~v1 v2 = du_linesOf_154 v0 v2
du_linesOf_154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [T_Line_110]
du_linesOf_154 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             du_consM_146 (coe du_foldLine_142 (coe v0) (coe v2))
             (coe du_linesOf_154 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.foldLines
d_foldLines_160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [T_Line_110]
d_foldLines_160 v0 ~v1 v2 = du_foldLines_160 v0 v2
du_foldLines_160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [T_Line_110]
du_foldLines_160 v0 v1
  = coe
      du_linesOf_154 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_2948 (coe v1))
-- Once.LinCore.Compile.Report.here-line
d_here'45'line_170 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe T_Line_110 ->
  T_Line_110 ->
  [T_Line_110] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_here'45'line_170 ~v0 ~v1 v2 ~v3 ~v4 ~v5 = du_here'45'line_170 v2
du_here'45'line_170 ::
  Maybe T_Line_110 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_here'45'line_170 v0
  = coe
      seq (coe v0)
      (coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 erased)
-- Once.LinCore.Compile.Report.there-line
d_there'45'line_182 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe T_Line_110 ->
  T_Line_110 ->
  [T_Line_110] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_there'45'line_182 ~v0 ~v1 v2 ~v3 ~v4 v5
  = du_there'45'line_182 v2 v5
du_there'45'line_182 ::
  Maybe T_Line_110 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_there'45'line_182 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v1
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.linesOf-∈
d_linesOf'45''8712'_200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Line_110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_linesOf'45''8712'_200 v0 ~v1 ~v2 ~v3 v4 v5 ~v6
  = du_linesOf'45''8712'_200 v0 v4 v5
du_linesOf'45''8712'_200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_linesOf'45''8712'_200 v0 v1 v2
  = case coe v1 of
      (:) v3 v4
        -> case coe v2 of
             MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v7
               -> coe du_here'45'line_170 (coe du_foldLine_142 (coe v0) (coe v3))
             MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v7
               -> coe
                    du_there'45'line_182 (coe du_foldLine_142 (coe v0) (coe v3))
                    (coe du_linesOf'45''8712'_200 (coe v0) (coe v4) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.line-of-key
d_line'45'of'45'key_222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Line_110 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_line'45'of'45'key_222 v0 ~v1 v2 ~v3 ~v4
  = du_line'45'of'45'key_222 v0 v2
du_line'45'of'45'key_222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_line'45'of'45'key_222 v0 v1 v2 v3
  = coe
      du_linesOf'45''8712'_200 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_2948 (coe v1))
      v2
-- Once.LinCore.Compile.Report.linesOf-∋
d_linesOf'45''8715'_232 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Line_110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_linesOf'45''8715'_232 v0 v1 v2 v3 v4
  = case coe v3 of
      (:) v5 v6
        -> coe
             du_go_250 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6)
             (coe du_foldLine_142 (coe v0) (coe v5)) erased (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report._.go
d_go_250 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Line_110 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  Maybe T_Line_110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_250 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_go_250 v0 v1 v2 v3 v4 v6 v7 v8
du_go_250 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Line_110 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe T_Line_110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_250 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> case coe v7 of
             MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v11
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 erased)
                       (coe v6))
             MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v11
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                       (coe
                          d_linesOf'45''8715'_232 (coe v0) (coe v1) (coe v2) (coe v4)
                          (coe v11)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54
                          (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                (coe
                                   d_linesOf'45''8715'_232 (coe v0) (coe v1) (coe v2) (coe v4)
                                   (coe v11)))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                d_linesOf'45''8715'_232 (coe v0) (coe v1) (coe v2) (coe v4)
                                (coe v11)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe
                   d_linesOf'45''8715'_232 (coe v0) (coe v1) (coe v2) (coe v4)
                   (coe v7)))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54
                   (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe
                            d_linesOf'45''8715'_232 (coe v0) (coe v1) (coe v2) (coe v4)
                            (coe v7)))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         d_linesOf'45''8715'_232 (coe v0) (coe v1) (coe v2) (coe v4)
                         (coe v7)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.key-of-line
d_key'45'of'45'line_284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  T_Line_110 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_key'45'of'45'line_284 v0 v1 v2 v3
  = coe
      d_linesOf'45''8715'_232 (coe v0) (coe v1) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_2948 (coe v2))
-- Once.LinCore.Compile.Report.showOwn
d_showOwn_288 ::
  T_Own_104 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showOwn_288 v0
  = case coe v0 of
      C_owned_106 -> coe ("owned" :: Data.Text.Text)
      C_borrowed_108 -> coe ("borrowed" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.showLine
d_showLine_290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Line_110 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showLine_290 ~v0 ~v1 v2 = du_showLine_290 v2
du_showLine_290 ::
  T_Line_110 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showLine_290 v0
  = case coe v0 of
      C_line_124 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("fold " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.SourcePath.d_showPath_84 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (" " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (d_showOwn_288 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (" " :: Data.Text.Text)
                         (coe
                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.du_showVerdict_1054
                            (coe v3))))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.insertS
d_insertS_298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_insertS_298 ~v0 ~v1 v2 v3 = du_insertS_298 v2 v3
du_insertS_298 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
du_insertS_298 v0 v1
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.String.Properties.d__'61''61'__86 (coe v0)
                (coe v2))
             (coe v1)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Relation.Nullary.Decidable.Core.du_isYes_132
                   (coe
                      MAlonzo.Code.Data.String.Properties.d__'60''63'__64 (coe v0)
                      (coe v2)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                   (coe du_insertS_298 (coe v0) (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.sortUniq
d_sortUniq_308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_sortUniq_308 ~v0 ~v1 v2 = du_sortUniq_308 v2
du_sortUniq_308 ::
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
du_sortUniq_308 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe du_insertS_298 (coe v1) (coe du_sortUniq_308 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.reportText
d_reportText_314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_reportText_314 v0 ~v1 v2 = du_reportText_314 v0 v2
du_reportText_314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_reportText_314 v0 v1
  = coe
      MAlonzo.Code.Data.String.Base.d_concat_28
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe ("# once --report 1\n" :: Data.Text.Text))
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe
               (\ v2 ->
                  coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20 v2
                    ("\n" :: Data.Text.Text)))
            (coe
               du_sortUniq_308
               (coe
                  MAlonzo.Code.Data.List.Base.du_map_22 (coe du_showLine_290)
                  (coe du_foldLines_160 (coe v0) (coe v1))))))
